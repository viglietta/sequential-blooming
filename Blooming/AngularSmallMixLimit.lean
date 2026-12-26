import Blooming.AngularSmallMixOrder
import Blooming.AngularSmallLimitSetup

namespace Bloom.Plan.EmitPlane.Instrument.Blend
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {c : ℚ} {v : Fixed} {p : Nat} {y z : ℚ}
open Realize Filter Topology Spatial Target
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {w : Tangent.Point}
    {k : α → Nat} {ξ : α → ℚ} {input : α → Fixed} {α₀ : α → ℚ}

def C₀ := (Real.sqrt 19395369)⁻¹
def K₀ := Real.sqrt 229
def coeff₀ (x : ℝ) := C₀*((1-x*x)*(81*K₀)+8460*x)
def fraction (x : ℝ) := coeff₀ x / (coeff₀ x + 2*x)

theorem positive {x : ℝ} (b : Band x) : 0 < coeff₀ x + 2*x := by
  have h : 0 < x := by linarith only [b.1]
  have z : 0 < 1-x*x := by nlinarith only [b.1,b.2]
  unfold coeff₀ C₀ K₀
  positivity

theorem weight_limit (q : Tendsto (fun i => Scale.dyadic (k i)) ℱ (𝓝 0)) :
    Tendsto (fun i => (parentMag (k i):ℝ)) ℱ (𝓝 C₀) ∧
    Tendsto (fun i => (axisMag (k i):ℝ)) ℱ (𝓝 K₀) := by
  constructor
  · have v (i) : (parentMag (k i):ℝ) ≤ C₀ ∧ C₀ < parentMag (k i) + Scale.dyadic (k i) :=
      by simpa only [parentMag,C₀,Rat.cast_ofNat] using (error 19395369 (k i) (by norm_num)).2
    have low : Tendsto (fun i => C₀ - Scale.dyadic (k i)) ℱ (𝓝 C₀) := by
      simpa using q.const_sub C₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun i => by linarith only [v i]) (fun i => (v i).1)
  have v (i) : (axisMag (k i):ℝ) ≤ K₀ ∧ K₀ < axisMag (k i) + Scale.dyadic (k i) :=
    by simpa only [axisMag,K₀,Rat.cast_ofNat] using (root_error 229 (k i) (by norm_num)).2
  have low : Tendsto (fun i => K₀ - Scale.dyadic (k i)) ℱ (𝓝 K₀) := by
    simpa using q.const_sub K₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
    (fun i => by linarith only [v i]) (fun i => (v i).1)

theorem j_limit {x : ℝ} (b : Band x)
    (q : Tendsto (fun i => Scale.dyadic (k i)) ℱ (𝓝 0))
    (s : Tendsto (fun i => (ξ i:ℝ)) ℱ (𝓝 x)) :
    Tendsto (fun i => (j (k i) (ξ i):ℝ)) ℱ (𝓝 (fraction x)) := by
  obtain ⟨g,h⟩ := weight_limit q
  have a := g.mul ((((s.mul s).const_sub 1).mul (h.const_mul 81)).add (s.const_mul 8460))
  apply (a.div (a.add (s.const_mul 2)) (positive b).ne').congr'
  exact Eventually.of_forall fun i => by simp [j,A]

theorem turn_limit (pos : ∀ᶠ i in ℱ, 0 < α₀ i ∧ α₀ i ≤ 1/4096)
    (q : Tendsto (fun i => (step (α₀ i) (input i):ℝ)) ℱ (𝓝 0)) :
    Tendsto (fun i => (turnBy (α₀ i) (input i):ℝ)) ℱ (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
    (pos.mono fun i t => (turn_bounds t.1 t.2 (input i)).1.le)
    (pos.mono fun i t => (turn_bounds t.1 t.2 (input i)).2)

theorem both (box : Cert.Brackets Cert.Ref.bounds w)
    (pos : ∀ᶠ i in ℱ, 0 < α₀ i ∧ α₀ i ≤ 1/4096)
    (q : Tendsto (fun i => (step (α₀ i) (input i):ℝ)) ℱ (𝓝 0))
    (s : Tendsto (fun i => (ξ i:ℝ)) ℱ (𝓝 (w .y))) :
    Tendsto (fun i => (l (α₀ i) (input i) (ξ i):ℝ)) ℱ (𝓝 (fraction (w .y))) ∧
    Tendsto (fun i => (r (α₀ i) (input i) (ξ i):ℝ)) ℱ (𝓝 (fraction (w .y))) := by
  have m := precision_limit (pos.mono fun _ h => h.1) q
  have b := band box (t:=w .y) (by norm_num)
  refine ⟨j_limit b m ?_,j_limit b m s⟩
  have t := turn_limit pos q
  have z := (s.add t).div ((s.mul t).const_sub 1) (by norm_num)
  rw [add_zero,mul_zero,sub_zero,div_one] at z
  apply z.congr'
  exact Eventually.of_forall fun i => by simp [add]

end
end Bloom.Plan.EmitPlane.Instrument.Blend
