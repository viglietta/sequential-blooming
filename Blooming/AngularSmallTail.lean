import Blooming.AngularSmallScale

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}

variable {a : Axes} {δ R : ℝ}

def data (s : r.Signs) : Realize.Data := ⟨n,s.body,s.table⟩

def Pins (s : r.Signs) (R : ℝ) :=
  ∀ j : Fin (n+16), mag (s.body.pin j) ≤ R

theorem pin_caps (s : r.Signs) (R : ℝ) (h : ∀ v ∈ vertices n, mag (Target.real (r.locate v)) ≤ R) :
    Pins s R := fun i => h _ (Raw.endpoint_spec s.positive i).1

theorem step_cost (s : r.Signs) (cap : Pins s R) (i : Fin (n+16)) {k : ℝ}
    (h : mag (s.body.hinge i).w ≤ k) : cost (s.body.hinge i) ≤ 2*k*(1+R) := by
  have u := (mag_nn _).trans h
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
    (add_le_add le_rfl (cap i)) (add_nonneg zero_le_one (mag_nn _)) (by positivity)

theorem partial_cost (s : r.Signs) (e : Matches a r f κ) (m : f.mass ≤ 1/4096)
    (cap : Pins s R) (k : Nat) (h : k ≤ n) :
    budget s.body ((Pattern.segment k h).map idx) ≤ 24 * Mesh.sumTo f.β k * (1+R) := by
  induction k with
  | zero => simp [Pattern.segment,budget,Mesh.sumTo]
  | succ k ih =>
    let i : Fin n := ⟨k,h⟩
    have u := step_cost s cap _ (ordinary s e m i)
    have b := ih (Nat.le_of_succ_le h)
    rw [Pattern.segment,List.map_append,List.map_singleton]
    rw [Mesh.sumTo,dite_eq_left (show k < n from h)]
    simp only [budget,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at b ⊢
    refine le_trans (add_le_add b u) ?_
    dsimp only [i]
    exact le_of_eq (by ring)

theorem tail_cost (s : r.Signs) (e : Matches a r f κ) (u : f.Small δ κ)
    (k : κ ≤ 1/16) (cap : Pins s R) :
    budget (data s).body (data s).tail ≤ 18 * κ * (1+R) := by
  have m := u.budget.trans (div_le_div_of_nonneg_right u.one (by norm_num))
  have b := partial_cost s e m cap n le_rfl
  have g := step_cost s cap _ (guard s e m u.pos k)
  have p : 0 ≤ 1+R := add_nonneg zero_le_one ((mag_nn _).trans (cap (idx (.inl .guard))))
  have h : 24 * f.mass + 2*(8*κ) ≤ 18 * κ := by linarith only [u.pos,u.budget]
  change budget s.body (((Pattern.segment (n:=n) n le_rfl) ++ [Sum.inl Trace.Flag.guard]).map idx) ≤ _
  rw [List.map_append,List.map_singleton]
  simp only [budget,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at b ⊢
  refine le_trans (add_le_add b g) ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right h p

end
end Bloom.Angular.Fan
