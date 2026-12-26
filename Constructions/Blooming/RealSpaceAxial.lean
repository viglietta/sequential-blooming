import Blooming.RealSpaceVectors
namespace Bloom.Search.RealSpace
open Spatial
variable {n : Nat}
def normalCode (d : Table n) (f : Face n) : Dir :=
  ⟨.rat (d (.inl (f,0))),.rat (d (.inl (f,1))),.rat (d (.inl (f,2)))⟩
def pinCode (d : Table n) (j : Fin n) : Dir :=
  ⟨.rat (d (.inr (.inr (j,0)))),.rat (d (.inr (.inr (j,1)))),.rat (d (.inr (.inr (j,2))))⟩
def unitCode (d : Table n) (f : Face n) : Dir :=
  let a := d (.inl (f,0))
  let b := d (.inl (f,1))
  let c := d (.inl (f,2))
  Dir.scale (.inv (.root (a*a+b*b+c*c))) (normalCode d f)

def axisCode (r : Packet n) (j : Fin n) : Dir :=
  (unitCode r.data j.succ).axis (unitCode r.data (r.tree.parent j))

variable {D : Solid n} {r : Packet n} (rep : Represents r D)
theorem unit_ok (rep : Represents r D) (f : Face n) : (unitCode r.data f).val = D.plane f := by
  obtain ⟨c,hc,h,_⟩ := rep.form f
  have a := D.unit f
  rw [← h,norm_scale] at a
  have u : Real.sqrt (sq (fromTable r.data f)) = c⁻¹ := by
    apply (Real.sqrt_eq_iff_eq_sq (nonneg _) (by positivity)).mpr
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_right a
  dsimp only [unitCode,Dir.scale_val,K.val]
  simp only [Rat.cast_add,Rat.cast_mul]
  change (Real.sqrt (sq (fromTable r.data f)))⁻¹ • fromTable r.data f = _
  rw [u,inv_inv,h]

theorem axis_ok (rep : Represents r D) (j : Fin n) : (axisCode r j).val = (D.hinge j).w := by
  rw [axisCode,Dir.axis_val,unit_ok rep,unit_ok rep,rep.tree]
  rfl

structure Lift where
  den : P
  num : Forms

namespace Lift
def start : Lift := ⟨.o,.origin⟩
def Bound (x : Lift) (k : Nat) := x.den.deg ≤ k ∧ x.num.Bound k
def At (x : Lift) (t : Time) (v p : V) := 0 < x.den.val t ∧ x.num.val t v = x.den.val t • p

def move (x : Lift) (a w : Dir) (q : P) : Lift :=
  let c := (x.num.sub ((Forms.of a).mul x.den)).wedge w
  let d := P.o.add ((q.mul q).mul (.c (w.inner w)))
  ⟨d.mul x.den, ((x.num.mul d).add (c.mul (P.two.mul q))).add
    ((c.wedge w).mul (P.two.mul (q.mul q)))⟩

theorem start_at (t : Time) (v : V) : start.At t v v := by
  simp [At,start,P.o,P.val,K.val]

theorem start_bound : start.Bound 0 := ⟨le_rfl,Forms.start⟩

theorem Bound.move {x : Lift} {k j : Nat} (hx : x.Bound k) (a w : Dir)
    {q : P} (e : q.deg ≤ j) : (x.move a w q).Bound (2*j+k) := by
  have d : (P.o.add ((q.mul q).mul (.c (w.inner w)))).deg ≤ 2*j := by
    simp only [P.o,P.deg]; omega
  have c := (hx.2.sub ((Forms.of_bound a).mul hx.1 (Nat.add_zero _).le)).wedge w
  exact ⟨Nat.add_le_add d hx.1, ((hx.2.mul d le_rfl).add
    (c.mul (j:=2*j) (by simp only [P.two,P.deg];omega) le_rfl)).add
    ((c.wedge w).mul (j:=2*j) (by simp only [P.two,P.deg];omega) le_rfl)⟩

private theorem pMul (x y : P) (t : Time) :
    (x.mul y).val t = x.val t*y.val t := rfl

theorem move_at {x : Lift} {t : Time} {v p : V} (hx : x.At t v p) (a w : Dir) (q : P) :
    (x.move a w q).At t v (a.val + turn w.val (q.val t) (p-a.val)) := by
  let d := denom w.val (q.val t)
  have hd : 0 < d := denom_pos ..
  have ed : (P.o.add ((q.mul q).mul (.c (w.inner w)))).val t = d := by
    simp [d,denom,Spatial.sq,P.val,Dir.inner_val,P.o,K.val,pow_two]
  have two : P.two.val t = 2 := by simp [P.two,P.val,K.val]
  simp only [At,move,pMul,Forms.add_val,Forms.sub_val,Forms.mul_val,Forms.wedge_val,
    Forms.of_val,ed,two,hx.2]
  have eq : a.val + turn w.val (q.val t) (p-a.val) =
      p + (2*q.val t/d) • cross w.val (p-a.val) +
      (2*q.val t^2/d) • cross w.val (cross w.val (p-a.val)) := by
    rw [turn,←add_assoc,←add_assoc,add_sub_cancel]
  rw [eq,← smul_sub, cross_smul,cross_smul]
  refine ⟨mul_pos hd hx.1,?_⟩
  simp only [smul_add,smul_smul]
  rw [show d*x.den.val t*(2*q.val t/d) = 2*q.val t*x.den.val t by field_simp,
    show d*x.den.val t*(2*q.val t^2/d) = 2*(q.val t*q.val t)*x.den.val t by field_simp]

end Lift
end Bloom.Search.RealSpace
