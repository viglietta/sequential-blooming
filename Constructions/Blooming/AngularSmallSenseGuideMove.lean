import Blooming.AngularSmallSenseGuide
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local
open Trace (Flag)

variable {b f : α → ℝ}

theorem Near.time_zero (h : Near ℱ b f (fun _ => 0) 0) (u : α → Time) :
    Near ℱ b (fun i => (u i).val*f i) (fun _ => 0) 0 := by
  obtain ⟨K,a,z⟩ := h.bound
  have g (i : α) : |(u i).val*f i| ≤ |f i| := by
    rw [abs_mul,abs_of_nonneg (u i).property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) (u i).property.2
  refine ⟨?_,tendsto_const_nhds,K,a,?_⟩
  · have l := h.left.abs
    have r := l.neg
    rw [abs_zero] at l
    rw [abs_zero,neg_zero] at r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le r l
      (fun i => (abs_le.mp (g i)).1) (fun i => (abs_le.mp (g i)).2)
  filter_upwards [z] with i e
  rw [sub_zero] at e ⊢
  exact (g i).trans e

theorem Close.time_zero {F : α → V} (h : Close ℱ b F (fun _ => 0) 0) (u : α → Time) :
    Close ℱ b (fun i => (u i).val • F i) (fun _ => 0) 0 :=
  ⟨h.x.time_zero u,h.y.time_zero u,h.z.time_zero u⟩

theorem turn_as (x y : V) (t : ℝ) : turn (t • x) 1 y = turn x t y := by
  rw [turn,turn,denom,denom,square_scale,left_scale,left_scale,cross_smul]
  simp only [one_pow,one_mul,mul_one,smul_smul]
  congr 2 <;> ring

private theorem flat (x : V) : turn 0 1 x = x := by ext <;> simp [turn,cross]

def Base (x : Sample) (u : Fin (dim x) → Time) :=
  (u (x.specimen.index .A)).val = 0 ∧ (u (x.specimen.index .a)).val = 0

theorem moving {x : Sample} {u : Fin (dim x) → Time} (b : Base x u) (p : V) :
    (body x).world u (A x) p =
    x.specimen.node (pivot .G) + turn ((u (x.specimen.index .G)).val • pivotG x) 1
      (p-x.specimen.node (pivot .G)) := by
  let z := fun j => (u (x.specimen.index j)).val
  have e := x.specimen.on_route u z (fun _ => rfl) .a (by decide) p
  have a : z .A = 0 := b.1
  have h : z .a = 0 := b.2
  simp only [Data.follow,Pattern.fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,a,h,
    Hinge.initial] at e
  rw [turn_as]
  exact e.trans (x.specimen.at_pivot z .G (by decide) p)

theorem Trend.backing (h : Trend ℱ c X v) {s : ∀ i, Fin (dim (X i)) → Time}
    (m : ∀ i, Base (X i) (s i)) {f : α → V} {y : V} (l : Tendsto f ℱ (𝓝 y)) :
    Close ℱ (precision X) (fun i => (body (X i)).world (s i) (A (X i)) (f i)) f y := by
  have g := h.guide.time_zero (fun i => s i ((X i).specimen.index .G))
  have j := (h.past.legacy h.box).corners (pivot .G) (by decide)
  have p := Close.same (precision X) j
  have r := p.add (g.apply_turn ((Close.same (precision X) l).sub p))
  apply r.change
  · intro i;exact (moving (m i) _).symm
  · intro i;rw [flat,add_sub_cancel]
  rw [flat,add_sub_cancel]

end
end Bloom.Plan.MeshCert.Accuracy
