import Bloom.CertStrip

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref
open V

def On (sqrt : Root K) (vals : Param → K) (f : Plane) (p : Pt) :=
  dot (Expr.point sqrt vals f.N) (Expr.point sqrt vals p) = Expr.eval sqrt vals f.B

def determinant (p q r : Plane) := dot p.N (cross q.N r.N)

def regular (p q r : Plane) : Bool :=
  Expr.positive bounds (determinant p q r) || Expr.positive bounds (-(determinant p q r))

variable (sqrt : Root K) {vals : Param → K}

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem cramer (x y z : V K) (a b c : K) (nz : dot x (cross y z) ≠ 0) :
    let p := scale (1/dot x (cross y z))
      (scale a (cross y z) + scale b (cross z x) + scale c (cross x y))
    dot x p = a ∧ dot y p = b ∧ dot z p = c := by
  have inv := Field.mul_inv_cancel nz
  have hx : dot y (cross z x) = dot x (cross y z) := by simp only [dot,cross]; grind
  have hy : dot z (cross x y) = dot x (cross y z) := by simp only [dot,cross]; grind
  have hl (u v : V K) : dot u (cross u v) = 0 := by simp only [dot,cross]; grind
  have hr (u v : V K) : dot v (cross u v) = 0 := by simp only [dot,cross]; grind
  simp only [Arc.project_scale,Arc.linear,hx,hy,hl,hr,Field.div_eq_mul_inv]
  grind

theorem solved (params : Brackets bounds vals) (x y z : Plane) (ok : regular x y z = true) :
    On sqrt vals x (vertex x y z) ∧ On sqrt vals y (vertex x y z) ∧ On sqrt vals z (vertex x y z) := by
  let p := Expr.point sqrt vals
  let e := Expr.eval sqrt vals
  have nz : dot (p x.N) (cross (p y.N) (p z.N)) ≠ 0 := by
    rcases Bool.or_eq_true _ _ |>.mp ok with h | h
    · have hh : 0 < dot (p x.N) (cross (p y.N) (p z.N)) := Expr.pos sqrt params h
      grind
    · have hh : 0 < -dot (p x.N) (cross (p y.N) (p z.N)) := Expr.pos sqrt params h
      grind
  let pt := scale ((↑(1:Int) : K)/dot (p x.N) (cross (p y.N) (p z.N)))
    (scale (e x.B) (cross (p y.N) (p z.N)) + scale (e y.B) (cross (p z.N) (p x.N)) +
      scale (e z.B) (cross (p x.N) (p y.N)))
  change dot (p x.N) pt = e x.B ∧ dot (p y.N) pt = e y.B ∧ dot (p z.N) pt = e z.B
  dsimp only [pt]
  rw [Ring.intCast_one]
  exact cramer _ _ _ _ _ _ nz

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem normalize {x : Plane} {p : Pt} (hx : On sqrt vals x p) :
    On sqrt vals (normalized x) p := by
  change dot (scale ((↑(1:Int) : K)/Expr.eval sqrt vals x.N.y) (Expr.point sqrt vals x.N))
    (Expr.point sqrt vals p) = Expr.eval sqrt vals x.B / Expr.eval sqrt vals x.N.y
  unfold On at hx
  have e (a : K) (u v : V K) : dot (scale a u) v = a*dot u v := by simp only [dot,scale]; grind
  rw [Ring.intCast_one,e,hx,Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem on_base (vals : Param → K) (i j k : Nat) :
    On sqrt vals (base i j k) (old i) ∧ On sqrt vals (base i j k) (old j) ∧
    On sqrt vals (base i j k) (old k) := by
  let p := Expr.point sqrt vals (old i)
  let q := Expr.point sqrt vals (old j)
  let r := Expr.point sqrt vals (old k)
  let n := cross (q-p) (r-p)
  refine ⟨rfl,?_,?_⟩
  · change dot n q = dot n p
    simp only [n,dot,cross,sub_eq]
    grind
  · change dot n r = dot n p
    simp only [n,dot,cross,sub_eq]
    grind

end Ref
end Bloom.Cert
