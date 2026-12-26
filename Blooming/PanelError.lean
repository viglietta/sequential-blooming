import Blooming.RealizeNormals
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
noncomputable section
variable {α : Type} {ℱ : Filter α} {b f g x y : α → ℝ} {u v : ℝ}

structure Near (ℱ : Filter α) (b f g : α → ℝ) (u : ℝ) : Prop where
  left : Tendsto f ℱ (𝓝 u)
  right : Tendsto g ℱ (𝓝 u)
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in ℱ, |f i - g i| ≤ K * |b i|

namespace Near

theorem same (b : α → ℝ) (h : Tendsto f ℱ (𝓝 u)) : Near ℱ b f f u :=
  ⟨h,h,0,le_rfl,Eventually.of_forall (by simp)⟩

theorem const (ℱ : Filter α) (b : α → ℝ) (u : ℝ) :
    Near ℱ b (fun _ => u) (fun _ => u) u := same _ tendsto_const_nhds

variable (h : Near ℱ b f g u) (k : Near ℱ b x y v)
include h

theorem symm : Near ℱ b g f u := by
  obtain ⟨a,p,t⟩ := h.bound
  exact ⟨h.right,h.left,a,p,t.mono fun i e => by rw [abs_sub_comm];exact e⟩

theorem trans {j : α → ℝ} (r : Near ℱ b g j u) : Near ℱ b f j u := by
  obtain ⟨a,p,t⟩ := h.bound
  obtain ⟨z,q,l⟩ := r.bound
  refine ⟨h.left,r.right,a+z,add_nonneg p q,?_⟩
  filter_upwards [t,l] with i m n
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add m n)

theorem neg : Near ℱ b (fun i => -f i) (fun i => -g i) (-u) := by
  obtain ⟨a,p,t⟩ := h.bound
  refine ⟨h.left.neg,h.right.neg,a,p,?_⟩
  filter_upwards [t] with i m
  rw [neg_sub_neg,abs_sub_comm]
  exact m

theorem inv (nz : u ≠ 0) : Near ℱ b (fun i => (f i)⁻¹) (fun i => (g i)⁻¹) u⁻¹ := by
  obtain ⟨a,p,t⟩ := h.bound
  have e : 0 < |u*u|/2 := half_pos (abs_pos.mpr (mul_ne_zero nz nz))
  refine ⟨h.left.inv₀ nz,h.right.inv₀ nz,a/(|u*u|/2),by positivity,?_⟩
  filter_upwards [t,(h.left.mul h.right).abs.eventually
    (lt_mem_nhds (show |u*u|/2 < |u*u| by linarith only [e]))] with i m n
  have r := abs_pos.mp (lt_trans e n)
  rw [inv_sub_inv (left_ne_zero_of_mul r) (right_ne_zero_of_mul r),abs_div,abs_sub_comm,
    div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) m e (le_of_lt n)

theorem sqrt (pos : 0 < u) :
    Near ℱ b (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i)) (Real.sqrt u) := by
  obtain ⟨a,p,t⟩ := h.bound
  have e := Real.sqrt_pos.mpr pos
  refine ⟨h.left.sqrt,h.right.sqrt,a/Real.sqrt u,by positivity,?_⟩
  filter_upwards [t,h.left.eventually (lt_mem_nhds pos),h.right.eventually (lt_mem_nhds pos),
    (h.left.sqrt.add h.right.sqrt).eventually
      (lt_mem_nhds (lt_add_of_pos_right (Real.sqrt u) e))] with i m q r l
  rw [div_mul_eq_mul_div,le_div_iff₀ e]
  apply (mul_le_mul_of_nonneg_left (le_of_lt l) (abs_nonneg _)).trans
  rw [← abs_of_pos (e.trans l),←abs_mul,show ∀ x y : ℝ, (x-y)*(x+y) = x^2-y^2 by intros;ring,
    Real.sq_sqrt (le_of_lt q),Real.sq_sqrt (le_of_lt r)]
  exact m

include k

theorem add : Near ℱ b (fun i => f i + x i) (fun i => g i + y i) (u+v) := by
  obtain ⟨a,p,t⟩ := h.bound
  obtain ⟨z,q,l⟩ := k.bound
  refine ⟨h.left.add k.left,h.right.add k.right,a+z,add_nonneg p q,?_⟩
  filter_upwards [t,l] with i m n
  rw [add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add m n)

theorem sub : Near ℱ b (fun i => f i - x i) (fun i => g i - y i) (u-v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul : Near ℱ b (fun i => f i * x i) (fun i => g i * y i) (u*v) := by
  obtain ⟨a,p,t⟩ := h.bound
  obtain ⟨z,q,l⟩ := k.bound
  refine ⟨h.left.mul k.left,h.right.mul k.right,a*(|v|+1)+(|u|+1)*z,by positivity,?_⟩
  filter_upwards [t,l,k.left.abs.eventually (gt_mem_nhds (lt_add_one |v|)),
    h.right.abs.eventually (gt_mem_nhds (lt_add_one |u|))] with i m n r s
  rw [show f i*x i - g i*y i = (f i-g i)*x i + g i*(x i-y i) by ring,add_mul,
     mul_right_comm a, mul_assoc (|u|+1)]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul m (le_of_lt r) (abs_nonneg _) (by positivity))
    (mul_le_mul (le_of_lt s) n (abs_nonneg _) (by positivity))

theorem div (nz : v ≠ 0) : Near ℱ b (fun i => f i/x i) (fun i => g i/y i) (u/v) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv nz)

end Near
end
end Bloom.Plan.MeshCert.Accuracy
