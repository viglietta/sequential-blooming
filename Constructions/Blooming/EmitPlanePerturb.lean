import Blooming.RootCheck

namespace Bloom.Plan.EmitPlane.Correct
open Cert Cert.Ref Cert.Ref.Tangent
open V

inductive Knob
  | r | d | offset | low | ordinate | excess | velocity
  deriving DecidableEq, Repr

abbrev Atom := Param ⊕ Knob
abbrev Ex := Expr Atom
abbrev Vec := V Ex

def lift : Expr Param → Ex
  | .input i => .input (.inl i)
  | .integer n => .integer n
  | .neg f => -lift f
  | .add f g => lift f + lift g
  | .sub f g => lift f - lift g
  | .mul f g => lift f * lift g
  | .div f g => lift f / lift g
  | .sqrt f => .sqrt (lift f)

def vec (p : Pt) : Vec := ⟨lift p.x,lift p.y,lift p.z⟩
def δ (i : Knob) : Ex := .input (.inr i)

def extra (b : Param → Box) : Atom → Box := Sum.elim b (fun _ => ⟨-1000000,1000000⟩)
def R := vec edge
def D := vec (cross (unit (cross edge D4)) edge)
def S := vec (unit (cross edge D4))
def W := S - scale (δ .r) R - scale (δ .d) D
def A : Vec := ⟨25,-10,-2⟩
def H : Vec := ⟨0,-1,0⟩

def meet (a b c : Vec) (α β γ : Ex) : Vec :=
  scale (1/dot a (cross b c))
    (scale α (cross b c) + scale β (cross c a) + scale γ (cross a b))

def V0 := meet H A W 0 1440 (δ .offset)
def cap := meet A W (vec normal) 1440 (δ .offset) (δ .low)
def arm := vec (axis F y edge)
def leg := vec (axis F y (axis edge (-h) dir))
def probe := scale (dot R V0) arm + scale (dot D V0) leg
def height := dot (vec Y) probe - δ .ordinate
def excess := dot (vec L) probe - lift m*dot (vec F) probe -
    lift (dot L baseB - m*dot F baseB) - δ .excess
def velocity := dot (cross (vec F) (vec normal)) cap + δ .velocity
def shift (i : Param) : Ex :=
  let a := weights i
  (Expr.integer a.1*height + Expr.integer a.2.1*excess +
    Expr.integer a.2.2*velocity)/1000000000000
def step (i : Param) : Ex := Expr.input (.inl i) - shift i

set_option maxRecDepth 8192
set_option maxHeartbeats 36000000
theorem midpoint (i : Param) :
    narrow (Expr.box (extra mid) (shift i)) (10^20) = true := by
  cases i <;> decide +kernel
theorem slopes (i j : Param) :
    narrow (Expr.slope (extra bounds) (.inl i) (step j)) (10^48) = true := by
  cases i <;> cases j <;> decide +kernel

theorem old_midpoint (i : Param) :
    narrow (Expr.box mid (err i)) (10^20) = true := by
  cases i <;> decide +kernel

theorem old_slopes (i j : Param) :
    narrow (Expr.slope bounds i (improve j)) (10^48) = true := by
  cases i <;> cases j <;> decide +kernel

end Bloom.Plan.EmitPlane.Correct
