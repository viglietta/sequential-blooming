import Blooming.RadicalBitsWire
import Bridge.TapeCycle

namespace Bloom.Search.RealSpace.Radical.Bits

inductive Label
| lit (b : Bool)
| op (mul : Bool)
| cond

abbrev Oracle := List Port → Nat → Label

def follow (a : Expr) : List Port → Expr
  | [] => a
  | p::l => child (follow a l) p

def lookup (a : Expr) (l : List Port) (i : Nat) : Label :=
  match follow a l with
  | .lit n => .lit (n.testBit i)
  | .op m .. => .op m
  | .cond .. => .cond

def index : Reg → Nat
  | .boot i => i
  | _ => 0

def act (w : Nat) (r : Reg) : Label → Action
  | .lit b =>
    match r with
    | .boot _ => .stop b
    | .answer v => .stop v
    | _ => .stop false
  | .op m => step w (.op m (.lit 0) (.lit 0)) r
  | .cond => step w (.cond (.lit 0) (.lit 0) (.lit 0) (.lit 0)) r

def fetch (o : Oracle) (w : Nat) (r : Reg) (l : Stack) :=
  act w r (o (l.map Prod.fst) (index r))

theorem fetch_eq (a : Expr) (w : Nat) (r : Reg) (l : Stack) :
    fetch (lookup a) w r l = step w (locate a l) r := by
  have e : follow a (l.map Prod.fst) = locate a l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rcases x with ⟨p,r⟩
      simp only [List.map_cons,follow,locate,ih]
  rw [fetch,lookup,e]
  cases locate a l <;> cases r <;> try rfl
  all_goals rename_i j;cases j <;> rfl

def back (o : Oracle) (w : Nat) : Stack → Bool → Result
  | [],b => .inl b
  | (_,r)::l,b =>
    match fetch o w r l with
    | .ask _ _ k => .inr (k b,l)
    | _ => .inl false

def localTick (o : Oracle) (w : Nat) (s : State) : Result :=
  match fetch o w s.1 s.2 with
  | .stop b => back o w s.2 b
  | .go r => .inr (r,s.2)
  | .ask p i _ => .inr (.boot i,(p,s.1)::s.2)

theorem localTick_eq (a : Expr) (w : Nat) : localTick (lookup a) w = tick w a := by
  have ret : back (lookup a) w = reply w a := by
    funext l b
    cases l with
    | nil => rfl
    | cons x l => rcases x with ⟨p,r⟩;simp only [back,reply,fetch_eq];cases step w (locate a l) r <;> rfl
  funext s
  simp only [localTick,tick,fetch_eq,ret]
  cases step w (locate a s.2) s.1 <;> rfl

namespace Wire

def oracleUpdate (k d : Nat) (o : Oracle) (l : Tape) :=
  (localTick o (2^k) (parse k d l)).map id (write k)

theorem oracle_eq (k d : Nat) (a : Expr) : oracleUpdate k d (lookup a) = update k d a := by
  funext l
  rw [oracleUpdate,localTick_eq,update]

def checkpoint (next : Tape → Sum Bool Tape) : Tape → Tape
  | false::l =>
    match next l with
    | .inl b => [true,b]
    | .inr y => false::y
  | _ => [true,false]

theorem Trace.cycle {next : Tape → Sum Bool Tape} {n : Nat} {l : Tape} {b : Bool}
    (h : Trace next n l b) :
    Bridge.Cycle.Trace (checkpoint next) (n+1) (false::l) b := by
  induction h with
  | done f out => exact .finish (Nat.succ_le_succ f) (by rw [checkpoint,out])
  | more f out _ ih => exact .next (Nat.succ_le_succ f) (by rw [checkpoint,out]) ih

def start (u d : Nat) := false :: write (u+d) (.boot 0,[])
def advance (u d : Nat) (o : Oracle) := checkpoint (oracleUpdate (u+d) d o)
def budget (u d : Nat) := size (u+d) d + 1

theorem initial {root : Expr} {u d : Nat} (h : Low u d root) (w : 0 < u) :
    Bridge.Cycle.Trace (advance u d (lookup root)) (budget u d) (start u d)
      (root.val.testBit 0) := by
  rw [advance,oracle_eq]
  exact (execute h w (i:=0) (by positivity)).cycle

end Wire
end Bloom.Search.RealSpace.Radical.Bits
