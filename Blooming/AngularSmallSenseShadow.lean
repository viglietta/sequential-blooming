import Blooming.AngularSmallSenseDrifting
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local

theorem Close.distance {F G : α → V} {b : α → ℝ} {u : V}
    (s : Tendsto G ℱ (𝓝 u)) (z : Tendsto b ℱ (𝓝 0)) {K : ℝ} (k : 0 ≤ K)
    (h : ∀ᶠ i in ℱ, dist (F i) (G i) ≤ K * |b i|) :
    Close ℱ b F G u := by
  have e : Tendsto (fun i => K * |b i|) ℱ (𝓝 0) := by simpa using z.abs.const_mul K
  have m := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall (fun i => dist_nonneg (x:=F i) (y:=G i))) h
  have f : Tendsto F ℱ (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have l := m.add (tendsto_iff_dist_tendsto_zero.mp s)
    rw [zero_add] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => dist_nonneg) (fun i => dist_triangle _ (G i) _)
  change ∀ᶠ i in ℱ, max (dist (F i).1 (G i).1)
    (max (dist (F i).2.1 (G i).2.1) (dist (F i).2.2 (G i).2.2)) ≤ K * |b i| at h
  simp only [max_le_iff,Real.dist_eq] at h
  exact ⟨⟨f.fst_nhds,s.fst_nhds,K,k,h.mono fun _ a => a.1⟩,
    ⟨f.snd_nhds.fst_nhds,s.snd_nhds.fst_nhds,K,k,h.mono fun _ a => a.2.1⟩,
    ⟨f.snd_nhds.snd_nhds,s.snd_nhds.snd_nhds,K,k,h.mono fun _ a => a.2.2⟩⟩

def viewQ (x : Sample) (s : Fin (dim x) → Time) := (body x).world s (origin x.input)
def viewW (x : Sample) (s : Fin (dim x) → Time) := (body x).world s (Local.W x)

theorem shadow (x : Sample) (s : Fin (dim x) → Time) (p : V) :
    dist (viewW x s p) (viewQ x s p) ≤ 113000 * Scale.kappa x.t * (1+mag p) := by
  let z := fun j => (s (x.specimen.index j)).val
  have y := x.specimen.shrink (f:=Pattern.number Pattern.W) (s:=s) (z:=z) (.inr rfl) (fun _ => rfl) p
  have w := x.specimen.on_route s z (fun _ => rfl) .Q (by decide) p
  rw [←w] at y
  exact (dist_le_mag ..).trans (y.trans (mul_le_mul_of_nonneg_right (x.profile.cost x.valid)
    (add_nonneg zero_le_one (mag_nn _))))

theorem Trend.shadow (h : Trend ℱ c X v) (s : ∀ i, Fin (dim (X i)) → Time)
    {F : α → V} {a y : V} (p : Tendsto F ℱ (𝓝 a))
    (g : Tendsto (fun i => viewQ (X i) (s i) (F i)) ℱ (𝓝 y)) :
    Close ℱ (shift X) (fun i => viewW (X i) (s i) (F i))
      (fun i => viewQ (X i) (s i) (F i)) y := by
  have e : Tendsto (fun i => mag (F i)) ℱ (𝓝 (mag a)) := (tend_dot p p).sqrt
  have q := mag_nn a
  apply Close.distance g h.shift_zero (K:=113000 * (1+(mag a+1))) (by positivity)
  filter_upwards [e.eventually (ge_mem_nhds (by linarith : mag a < mag a + 1))] with i b
  apply (Accuracy.shadow _ _ _).trans
  have j := shift_bounds (X i)
  have l : Scale.kappa (X i).t ≤ |shift X i| := j.2.2.trans (le_abs_self _)
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right b 1) (by norm_num))
    l (j.1.trans j.2.1) (by positivity)

end
end Bloom.Plan.MeshCert.Accuracy
