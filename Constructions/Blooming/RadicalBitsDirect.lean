import Blooming.RadicalBitsOracle

namespace Bloom.Search.RealSpace.Radical.Bits

inductive Part | pos | neg | den

def Part.get : Part → Triple → Expr
  | .pos,t => t.pos
  | .neg,t => t.neg
  | .den,t => t.den

inductive Cursor
| simple (v : Nat)
| test (a b : Part) (c : Code)
| atPart (i : Part) (c : Code)
| factor (i : Part) (a : Code) (j : Part) (b : Code)
| tie (i : Part) (c l z : Code)

inductive Head
| lit (n : Nat)
| op (m : Bool) (a b : Cursor)
| cond (a b y n : Cursor)

def Cursor.expr : Cursor → Expr
  | .simple v => .lit v
  | .test i j c => .cond (i.get (encode c)) (j.get (encode c)) (.lit 0) (.lit 1)
  | .atPart i c => i.get (encode c)
  | .factor i a j b => .op true (i.get (encode a)) (j.get (encode b))
  | .tie i c l z => .cond (encode c).neg (encode c).pos (i.get (encode z)) (i.get (encode l))

def Head.expr : Head → Expr
  | .lit n => .lit n
  | .op m x y => .op m x.expr y.expr
  | .cond a b y n => .cond a.expr b.expr y.expr n.expr

def Cursor.head : Cursor → Head
  | .simple v => .lit v
  | .test i j c => .cond (.atPart i c) (.atPart j c) (.simple 0) (.simple 1)
  | .factor i a j b => .op true (.atPart i a) (.atPart j b)
  | .tie i c l z => .cond (.atPart .neg c) (.atPart .pos c) (.atPart i z) (.atPart i l)
  | .atPart .pos (.lit q) => .lit q.num.toNat
  | .atPart .neg (.lit q) => .lit (-q.num).toNat
  | .atPart .den (.lit q) => .lit q.den
  | .atPart .den (.add a b) | .atPart .den (.sub a b) | .atPart .den (.mul a b) =>
    .op true (.atPart .den a) (.atPart .den b)
  | .atPart .pos (.add a b) =>
    .op false (.factor .pos a .den b) (.factor .den a .pos b)
  | .atPart .neg (.add a b) =>
    .op false (.factor .neg a .den b) (.factor .den a .neg b)
  | .atPart .pos (.sub a b) =>
    .op false (.factor .pos a .den b) (.factor .den a .neg b)
  | .atPart .neg (.sub a b) =>
    .op false (.factor .neg a .den b) (.factor .den a .pos b)
  | .atPart .pos (.mul a b) =>
    .op false (.factor .pos a .pos b) (.factor .neg a .neg b)
  | .atPart .neg (.mul a b) =>
    .op false (.factor .neg a .pos b) (.factor .pos a .neg b)
  | .atPart i (.choose c l z h) =>
    .cond (.atPart .pos c) (.atPart .neg c) (.tie i c l z) (.atPart i h)

theorem Cursor.head_ok (x : Cursor) : x.head.expr = x.expr := by
  cases x with
  | atPart i c => cases i <;> cases c <;> rfl
  | _ => rfl

def Head.down : Head → Port → Cursor
  | .op _ a _,.a | .cond a _ _ _,.a => a
  | .op _ _ b,.b | .cond _ b _ _,.b => b
  | .cond _ _ y _,.yes => y
  | .cond _ _ _ n,.no => n
  | _,_ => .simple 0

theorem Head.down_ok (h : Head) (p : Port) : (h.down p).expr = child h.expr p := by
  cases h <;> cases p <;> rfl

def Cursor.visit (x : Cursor) : List Port → Cursor
  | [] => x
  | p::l => (visit x l).head.down p

theorem Cursor.visit_ok (x : Cursor) (l : List Port) : (x.visit l).expr = follow x.expr l := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [visit,Head.down_ok,head_ok,ih,follow]

def Cursor.oracle (x : Cursor) (l : List Port) (i : Nat) : Label :=
  match (x.visit l).head with
  | .lit n => .lit (n.testBit i)
  | .op m .. => .op m
  | .cond .. => .cond

theorem Cursor.oracle_ok (x : Cursor) : x.oracle = lookup x.expr := by
  funext l i
  rw [oracle,lookup,← visit_ok,← head_ok (x.visit l)]
  cases (x.visit l).head <;> rfl

end Bloom.Search.RealSpace.Radical.Bits
