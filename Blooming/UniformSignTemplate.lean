import Blooming.UniformSignLower

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits

structure Env (A : Type) where
  z : A
  one : A
  minus : A
  rad : A
  nonpos : Bool
  same : Bool
  deriving Fintype

variable {A B : Type}

def Env.map (f : A → B) (e : Env A) : Env B :=
  ⟨f e.z,f e.one,f e.minus,f e.rad,e.nonpos,e.same⟩

def here (p : Port) (r : Role) : Tree A := .hole (some p) r

def templ (e : Env A) : Role → Kind A → Tree A
  | .begin,_ => .sign (.hole none .num)
  | .num,.lit a | .low,.lit a | .test,.lit a | .finish,.lit a => .lit a
  | .num,.root a => .root a
  | .num,.add => .add (.mul (here .a .num) (here .b .den)) (.mul (here .a .den) (here .b .num))
  | .num,.sub => .sub (.mul (here .a .num) (here .b .den)) (.mul (here .a .den) (here .b .num))
  | .num,.mul => .mul (here .a .num) (here .b .num)
  | .num,.inv => .mul (here .a .num) (here .a .den)
  | .den,.inv => .pick (.sign (here .a .num)) (.mul (here .a .num) (here .a .num)) (.lit e.one)
  | .den,.add | .den,.sub | .den,.mul => .mul (here .a .den) (here .b .den)
  | .den,_ => .lit e.one
  | .low,.root a => if e.same then .lit e.z else .root a
  | .high,.root _ => if e.same then .lit e.one else .lit e.z
  | .low,.mul => .add (.mul (here .a .low) (here .b .low))
      (.scale e.rad (.mul (here .a .high) (here .b .high)))
  | .high,.mul => .add (.mul (here .a .low) (here .b .high))
      (.mul (here .a .high) (here .b .low))
  | .low,.pick => .pick (here .a .test) (here .b .low) (here .yes .low)
  | .high,.pick => .pick (here .a .test) (here .b .high) (here .yes .high)
  | .low,.scale a => .scale a (here .a .low)
  | .high,.scale a => .scale a (here .a .high)
  | .test,.sign =>
    let x := here .a .low
    let y := here .a .high
    if e.nonpos then .sign x else
      .choose (.sign (.sub (.mul x x) (.scale e.rad (.mul y y)))) (.sign y)
        (.choose (.sub (.sign x) (.sign y)) (.lit e.z) (.sign x) (.lit e.z)) (.sign x)
  | .finish,.mul => .mul (here .a .finish) (here .b .finish)
  | .finish,.scale a => .mul (here .a .finish) (.lit a)
  | .finish,.sign => .choose (here .a .finish) (.lit e.minus) (.lit e.z) (.lit e.one)
  | .finish,.pick => .choose (here .a .finish) (here .b .finish) (here .yes .finish) (here .b .finish)
  | .test,.add => .lit e.z
  | r,.add => .add (here .a r) (here .b r)
  | r,.sub => .sub (here .a r) (here .b r)
  | .test,.choose => .choose (here .a .test) (here .b .test) (here .yes .test) (here .no .test)
  | .finish,.choose => .choose (here .a .finish) (here .b .finish) (here .yes .finish) (here .no .finish)
  | _,_ => .lit e.z

theorem templ_map (f : A → B) (e : Env A) (r : Role) (s : Kind A) :
    Tree.map f (templ e r s) = templ (e.map f) r (s.map f) := by
  rcases e with ⟨a,b,c,d,h,i⟩
  cases r <;> cases s <;> first | rfl | (cases h <;> cases i <;> rfl)

theorem templ_solid (e : Env A) (r : Role) (s : Kind A) :
    (templ e r s).head ≠ .hole := by
  rcases e with ⟨a,b,c,d,h,i⟩
  cases r <;> cases s <;> first | (intro e; contradiction) | (cases h <;> cases i <;> intro e <;> contradiction)

def markRoot : Kind ℚ → Option ℚ
  | .root a => some a
  | _ => none

def ground (q : ℚ) (s : Kind ℚ) : Env ℚ :=
  ⟨0,1,-1,C.rad q,decide (q ≤ 0),decide (markRoot s = some q)⟩

def render (q : ℚ) (x : Term) : Role → Term
  | .begin => .sign (fraction x).1
  | .num => (fraction x).1
  | .den => (fraction x).2
  | .low => (cut q x).lo
  | .high => (cut q x).hi
  | .test => (cut q x).gate
  | .finish => rational (bottom x).code

def move (x : Term) : Option Port → Term
  | none => x
  | some p => Tree.down 0 x p

def attach (q : ℚ) (x : Term) := fun p => render q (move x p)

theorem template_ok (q : ℚ) (x : Term) (r : Role) :
    (templ (ground q x.head) r x.head).fill (attach q x) = render q x r := by
  cases r <;> cases x <;> first | rfl | simp [ground,markRoot,Tree.head,templ,Tree.fill,
    here,render,cut,oneSign,norm]
  all_goals split <;> rfl

end Bloom.Search.RealSpace.Radical.Uniform
