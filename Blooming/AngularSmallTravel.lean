import Blooming.AngularSmallCriterion
import Blooming.AngularSmallTail

namespace Bloom.Angular
open Spatial Plan Plan.IntegerHull Pattern Realize
noncomputable section
variable {n : Nat} {d : IntegerHull.Data n} {P : Nat}

def shortChain (d : IntegerHull.Data n) (l : List (Fin (n+16))) (P : Nat) :=
  l.all fun i => smallCheck d i (P^2)

theorem short_motion (s : d.raw.Signs) (l : List (Fin (n+16))) (h : shortChain d l P = true)
    (p : 1 ≤ P) {R : ℝ} (cap : Fan.Pins s R) :
    budget s.body l * P ≤ l.length * (1+R) := by
  have u : 1 ≤ P^2 := Nat.one_le_pow 2 P p
  unfold shortChain at h
  rw [List.all_eq_true] at h
  induction l with
  | nil => simp [budget]
  | cons i l ih =>
    have b := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have w := (check_iff s i _ u).mp (h i List.mem_cons_self)
    push_cast at w
    change (P:ℝ)^2 * (mag (s.body.hinge i).w)^2 ≤ 1/4 at w
    rw [←mul_pow] at w
    have k : (P:ℝ) * mag (s.body.hinge i).w ≤ 1/2 :=
      le_of_sq_le_sq (by rw [div_pow];norm_num;exact w) (by norm_num)
    have step : cost (s.body.hinge i) * P ≤ 1+R := by
      unfold cost
      calc
        _ = (2*((P:ℝ) * mag (s.body.hinge i).w)) * (1+mag (s.body.hinge i).origin) := by ring
        _ ≤ 1+mag (s.body.hinge i).origin := mul_le_of_le_one_left
          (add_nonneg zero_le_one (mag_nn _)) (by linarith only [k])
        _ ≤ _ := add_le_add le_rfl (cap i)
    change (cost (s.body.hinge i) + budget s.body l) * P ≤ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,add_mul,one_mul]
    linarith only [b,step]

theorem short_displacement (s : d.raw.Signs) (l : List (Fin (n+16)))
    (h : shortChain d l P = true) (p : 1 ≤ P) {R : ℝ}
    (cap : Fan.Pins s R) (z : Fin (n+16) → Time) (x : V) :
    mag (s.body.action.place z l x - x) * P ≤ l.length * (1+R) * (1+mag x) := by
  calc
    _ ≤ budget s.body l * (1+mag x) * P :=
      mul_le_mul_of_nonneg_right (chain_motion ..) (Nat.cast_nonneg _)
    _ = budget s.body l * P * (1+mag x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (short_motion s l h p cap)
      (add_nonneg zero_le_one (mag_nn _))

theorem checkedPins (s : d.raw.Signs) (c : d.check = true) (w : d.ready = true) :
    Fan.Pins s 10000 := by
  apply Fan.pin_caps
  intro v m
  simp only [IntegerHull.Data.ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at w
  have k := radial (p:=d.vertex v) (IntegerHull.Data.pos c m) (w.2 v m).1
  rw [mag,Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  change Spatial.dot (Target.real (point (d.vertex v))) (Target.real (point (d.vertex v))) ≤ _
  rw [←Raw.cast_dot]
  norm_num
  exact_mod_cast k

end
end Bloom.Angular
