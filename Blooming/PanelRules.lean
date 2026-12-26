import Blooming.PanelErrorVec
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
noncomputable section
variable {α : Type} {ℱ : Filter α} {b f g x y : α → ℝ} {u v : ℝ}
variable {F G P Q : α → V} {U W : V}

theorem Near.change (h : Near ℱ b f g u) {w : ℝ}
    (l : ∀ i, f i = x i) (r : ∀ i, g i = y i) (m : u = w) :
    Near ℱ b x y w := by rw [←funext l,←funext r,←m]; exact h

theorem Close.change (h : Close ℱ b F G U)
    (l : ∀ i, F i = P i) (r : ∀ i, G i = Q i) (m : U = W) :
    Close ℱ b P Q W := by rw [←funext l,←funext r,←m];exact h

theorem Near.zero (b : α → ℝ) (l : Tendsto b ℱ (𝓝 0)) :
    Near ℱ b b (fun _ => 0) 0 :=
  ⟨l,tendsto_const_nhds,1,zero_le_one,Eventually.of_forall (by simp)⟩

theorem Close.norm (h : Close ℱ b F G U) (nz : 0 < Spatial.sq U) :
    Near ℱ b (fun i => mag (F i)) (fun i => mag (G i)) (mag U) :=
  (h.dot h).sqrt nz

theorem Close.unit (h : Close ℱ b F G U) (nz : 0 < Spatial.sq U) :
    Close ℱ b (fun i => dir (F i)) (fun i => dir (G i)) (dir U) :=
  h.smul ((Near.const _ _ 1).div (h.norm nz) (mag_pos nz).ne')

theorem Close.rotation (h : Close ℱ b F G U) (z : Close ℱ b P Q W) (a : 1+Spatial.dot U W ≠ 0) :
    Close ℱ b (fun i => vector (F i) (P i)) (fun i => vector (G i) (Q i)) (vector U W) :=
  (h.cross z).smul (((Near.const _ _ 1).add (h.dot z)).inv a)

theorem Close.apply_turn (h : Close ℱ b F G U) (z : Close ℱ b P Q W) :
    Close ℱ b (fun i => turn (F i) 1 (P i)) (fun i => turn (G i) 1 (Q i)) (turn U 1 W) := by
  have t := (Near.const ℱ b 1).add (((Near.const ℱ b ((1:ℝ)^2))).mul (h.dot h))
  have t₁ := (Near.const ℱ b (2*(1:ℝ))).div t (denom_pos U 1).ne'
  have t₂ := (Near.const ℱ b (2*(1:ℝ)^2)).div t (denom_pos U 1).ne'
  exact (z.add ((h.cross z).smul t₁)).add ((h.cross (h.cross z)).smul t₂)

theorem Close.zero_smul (h : Close ℱ b F G U) (t : Near ℱ b f (fun _ => 0) 0) :
    Close ℱ b (fun i => f i • F i) (fun _ => 0) 0 := by
  exact (h.smul t).change (fun _ => rfl) (fun _ => by simp) (by simp)

end
end Bloom.Plan.MeshCert.Accuracy
