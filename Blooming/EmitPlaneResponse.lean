import Blooming.EmitPlaneKnob

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Cert Cert.Ref Cert.Ref.Tangent
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

theorem Near.evaluate {β : Type} [DecidableEq β] {x : β → ℝ} {a : α → β → ℝ}
    {b : α → ℝ} {boxes : β → Box} {i : β} {f : Expr β}
    (hx : Brackets boxes x) (h : ∀ j, Near ℱ b (fun t => a t j) (fun _ => x j) (x j))
    (ok : (Expr.slope boxes i f).ok = true) :
    Near ℱ b (fun t => Expr.eval realRoot (a t) f) (fun _ => Expr.eval realRoot x f)
      (Expr.eval realRoot x f) := by
  induction f with
  | input i => exact h i
  | integer n => exact Near.const ..
  | neg f ih => exact (ih ok).neg
  | add f g a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact (a u).add (b v)
  | sub f g a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact (a u).sub (b v)
  | mul f g a b =>
    change ((Expr.slope boxes i f).ok && (Expr.box boxes g).ok &&
      ((Expr.box boxes f).ok && (Expr.slope boxes i g).ok)) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact (a ok.1.1).mul (b ok.2.2)
  | div f g a b =>
    let r := (Expr.box boxes g).inv
    change (((Expr.slope boxes i f).ok &&
      ((Expr.box boxes f).ok && r.ok && (Expr.slope boxes i g).ok)) &&
      r.ok && (Expr.box boxes g).nz) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact (a ok.1.1.1).div (b ok.1.1.2.2)
      (Cert.Fixed.nonzero (Expr.sound realRoot hx g) ok.2)
  | sqrt f ih =>
    change ((Expr.slope boxes i f).ok && _ && Expr.positive boxes f) = true at ok
    simp only [Bool.and_eq_true,Expr.positive] at ok
    exact (ih ok.1.1).sqrt (Expr.pos realRoot hx (Bool.and_eq_true _ _ |>.mpr ok.2))

local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

theorem null_ok : Correct.Admissible 0 := by intro j; simp

abbrev Trend.cost (X : α → Sample) (i : α) := Scale.nu (cap (X i).input) (X i).t
abbrev Trend.dial (c : α → ℚ) (X : α → Sample) (i : α) :=
  Forge.command (c i) (X i).input

namespace Trend
variable (g : Trend ℱ c X v)
include g

theorem update_near {x : Point} (hx : x ∈ region) (j : Param) :
    Near ℱ (cost X) (fun i => Correct.update (dial c X i) x j)
      (fun _ => Correct.update 0 x j) (Correct.update 0 x j) := by
  refine Near.evaluate (f:=Correct.step j) (a:=fun i => Correct.arg (dial c X i) x)
    (Correct.fit null_ok hx) ?_ ((Bool.and_eq_true _ _ |>.mp (Correct.slopes .u j)).1)
  rintro (i|i)
  · exact Near.const ..
  simpa only [Correct.arg,Sum.elim_inr,Pi.zero_apply,Rat.cast_zero] using g.knob_near i

theorem paid (i : α) :
    Scale.dyadic (Instrument.digits (c i) (X i).input) ≤ |cost X i| := by
  have h := Instrument.small (g.pos i) ((g.lim i).trans (Forge.limit_le.trans (by norm_num))) (X i).input
  rw [cost,g.step_eq]
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) h.big)
  exact ((le_mul_of_one_le_left (Scale.dyadic_pos _).le (by norm_num)).trans
    (digits_bound (g.pos i) (X i).input)).trans
      (pow_le_pow_of_le_one h.pos.le (h.tiny.trans h.unit) (by decide : 2 ≤ 6))

theorem controlled {x : Point} (hx : x ∈ region) (zero : Correct.readings 0 x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in ℱ,
      dist (Trial.base (c i) (X i).input) x ≤ K * |cost X i| := by
  have base : Correct.update 0 x = x := by rw [Correct.update_eq,adjust_iff,zero]
  obtain ⟨a,ha,u⟩ := (g.update_near hx .u).bound
  obtain ⟨b,hb,y⟩ := (g.update_near hx .y).bound
  obtain ⟨d,hd,h⟩ := (g.update_near hx .h).bound
  refine ⟨1+2*(a+b+d),by positivity,?_⟩
  filter_upwards [u,y,h] with i l m n
  let s := dial c X i
  have w : dist (Correct.update s x) x ≤ (a+b+d) * |cost X i| := by
    rw [base] at l m n
    apply (dist_pi_le_iff (by positivity)).mpr
    intro j
    rw [Real.dist_eq]
    cases j
    · exact l.trans (mul_le_mul_of_nonneg_right (by linarith only [hb,hd]) (abs_nonneg _))
    · exact m.trans (mul_le_mul_of_nonneg_right (by linarith only [ha,hd]) (abs_nonneg _))
    · exact n.trans (mul_le_mul_of_nonneg_right (by linarith only [ha,hb]) (abs_nonneg _))
  obtain ⟨r,⟨hr,e⟩,_⟩ := Forge.exact (g.pos i) (g.lim i) (X i).input
  have q : Correct.update s r = r := by rw [Correct.update_eq,adjust_iff]; exact e
  have j := (Correct.change (s:=s) (Forge.natural (g.pos i) (g.lim i) _)).half hr hx
  rw [q] at j
  let p := Trial.base (c i) (X i).input
  have k : dist p r ≤ |cost X i| :=
    (Forge.proximity (g.pos i) (g.lim i) _ hr e).trans
      ((mul_le_of_le_one_left (Scale.dyadic_pos _).le rad_bounds.2).trans (g.paid i))
  linarith only [dist_triangle p r x,dist_triangle r (Correct.update s x) x,j,w,k]

theorem cost_zero : Tendsto (cost X) ℱ (𝓝 0) := by
  have u := g.tend.pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
  · intro i
    exact mul_nonneg (by unfold cap; positivity) (sq_nonneg _)
  intro i
  rw [cost,g.step_eq]
  exact (Instrument.small (g.pos i) ((g.lim i).trans (Forge.limit_le.trans (by norm_num)))
    (X i).input).nu_limit

theorem reference {x : Point} (hx : x ∈ region) (zero : Correct.readings 0 x = 0)
    (j : Param) : Near ℱ (cost X)
      (fun i => Trial.base (c i) (X i).input j) (fun _ => x j) (x j) := by
  obtain ⟨K,p,e⟩ := g.controlled hx zero
  have a : ∀ᶠ i in ℱ,
      |Trial.base (c i) (X i).input j - x j| ≤ K * |cost X i| := by
    filter_upwards [e] with i h
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ j).trans h
  refine ⟨?_,tendsto_const_nhds,K,p,a⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_const_nhds (x:=K)).mul g.cost_zero.abs
  rw [abs_zero,mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg)
    (a.mono fun _ h => by rw [Real.dist_eq]; exact h)

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
