import Blooming.AngularSmallSenseView
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local
open Reference (truth)

theorem Close.size {F G : α → V} {u : V} {b : α → ℝ}
    (h : Close ℱ b F G u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in ℱ, mag (F i - G i) ≤ K*|b i| := by
  obtain ⟨a,pa,ha⟩ := h.x.bound
  obtain ⟨d,pd,hd⟩ := h.y.bound
  obtain ⟨e,pe,he⟩ := h.z.bound
  refine ⟨a+d+e,by positivity,?_⟩
  filter_upwards [ha,hd,he] with i x y z
  have l (p q : V) : mag (p-q) ≤ |p.1-q.1|+|p.2.1-q.2.1|+|p.2.2-q.2.2| := by
    have r := mag_sq (p-q)
    simp only [Spatial.sq,Spatial.dot,Prod.fst_sub,Prod.snd_sub] at r
    nlinarith only [r,mag_nn (p-q),abs_nonneg (p.1-q.1),abs_nonneg (p.2.1-q.2.1),
      abs_nonneg (p.2.2-q.2.2),sq_abs (p.1-q.1), sq_abs (p.2.1-q.2.1),sq_abs (p.2.2-q.2.2)]
  rw [add_mul,add_mul]
  exact (l _ _).trans (add_le_add (add_le_add x y) z)

theorem Close.forward {F G : α → V} {u y : V} {b : α → ℝ}
    (h : Close ℱ b F G u) (q : Tendsto b ℱ (𝓝 0)) {s : ∀ i, Fin (dim (X i)) → Time}
    (v : Tendsto (fun i => viewQ (X i) (s i) (G i)) ℱ (𝓝 y)) :
    Close ℱ b (fun i => viewQ (X i) (s i) (F i)) (fun i => viewQ (X i) (s i) (G i)) y := by
  obtain ⟨a,p,m⟩ := h.size
  apply Close.distance v q p
  filter_upwards [m] with i e
  have l := Contact.paired (body (X i)) (s i) (origin (X i).input) (F i) (G i) (F i) (G i)
  apply (dist_le_mag _ _).trans
  change mag (viewQ (X i) (s i) (F i) - viewQ (X i) (s i) (G i)) ≤ _
  exact (congrArg Real.sqrt l).trans_le e

end
end Bloom.Plan.MeshCert.Accuracy
