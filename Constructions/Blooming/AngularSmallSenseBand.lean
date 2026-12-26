import Blooming.AngularSmallSenseSignal
import Blooming.EmitPlaneWork
import Blooming.PanelSwivelControl
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

abbrev bandAt (c : α → ℚ) (X : α → Sample) := fun i => travel (c i) (X i).input

theorem Near.relax {x y : α → ℝ} {u : ℝ} (m : Near ℱ (precision X) x y u)
    (g : Trend ℱ c X truth) : Near ℱ (bandAt c X) x y u := by
  obtain ⟨a,b,t⟩ := m.bound
  refine ⟨m.left,m.right,a,b,?_⟩
  filter_upwards [t,g.fine,g.allow.eventually (eventually_ge_atTop 2000000000)] with i k f h
  apply k.trans
  apply mul_le_mul_of_nonneg_left _ b
  unfold precision bandAt
  rw [g.generated_scale i,abs_of_pos (f.travel_pos _),abs_of_nonneg
    (show 0 ≤ (τ (c i) (X i).input)^6 by positivity)]
  exact (le_mul_of_one_le_left (by positivity) (by norm_num)).trans (tip_size f h _)

theorem Close.relax {F G : α → V} {u : V} (m : Close ℱ (precision X) F G u)
    (g : Trend ℱ c X truth) : Close ℱ (bandAt c X) F G u :=
  ⟨m.x.relax g,m.y.relax g,m.z.relax g⟩

theorem Near.replace_left {b x y z : α → ℝ} {u : ℝ} (m : Near ℱ b x y u)
    (k : ∀ᶠ i in ℱ, x i = z i) : Near ℱ b z y u := by
  obtain ⟨a,p,t⟩ := m.bound
  refine ⟨m.left.congr' k,m.right,a,p,?_⟩
  filter_upwards [k,t] with i d l
  rwa [←d]

theorem Close.replace_left {b : α → ℝ} {F G H : α → V} {u : V} (m : Close ℱ b F G u)
    (k : ∀ᶠ i in ℱ, F i = H i) : Close ℱ b H G u :=
  ⟨m.x.replace_left (k.mono fun _ a => congrArg Prod.fst a),
    m.y.replace_left (k.mono fun _ a => congrArg (fun t => t.2.1) a),
    m.z.replace_left (k.mono fun _ a => congrArg (fun t => t.2.2) a)⟩

namespace Trend
open Dock
variable (g : Trend ℱ c X truth)
include g

theorem band_zero : Tendsto (bandAt c X) ℱ (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g.shift_zero
  · exact g.fine.mono fun i f => (f.travel_pos _).le
  filter_upwards [g.fine] with i f
  unfold shift
  rw [g.generated_scale i]
  exact f.travel_nu _

theorem band_error {x y : α → ℝ} {u : ℝ} (m : Near ℱ (bandAt c X) x y u) :
    ∀ᶠ i in ℱ, |x i - y i| ≤ allowance (c i) * travel (c i) (X i).input / 2 := by
  obtain ⟨K,_,t⟩ := m.bound
  filter_upwards [t,g.fine,g.allow.eventually (eventually_ge_atTop (2*K))] with i k f h
  apply k.trans
  unfold bandAt
  rw [abs_of_pos (f.travel_pos _)]
  linarith only [mul_le_mul_of_nonneg_right h (f.travel_pos (X i).input).le]

omit g in
theorem calibrated_unit {v : PhysicalTest.Point} (a : Cert.Brackets bounds v) :
    Spatial.sq (pt v Tangent.normal) = 1 := by
  rw [Spatial.sq,←Panel.normal_eq a,dot_turn,dot_turn]
  exact child_one a

theorem swivel_axis (w : ∀ i, Working (X i) (s i)) :
    Close ℱ (bandAt c X) (fun i => wallAxis (X i) (s i))
      (fun i => field (c i) (X i)) (pt truth Tangent.normal) := by
  have j := (g.window (fun i => (w i).viewing) (fun i => (w i).base)).1
  have q := (g.normal_Q (s:=s) (fun i => (w i).viewing)).relax g
  have b : Close ℱ (bandAt c X) (fun i => vectorQ (X i) (s i))
      (fun i => Dock.weighted (X i) (s i)) (pt truth Tangent.normal) := by
    apply Close.symm
    apply Close.distance q.left g.band_zero (K:=22002) (by norm_num)
    filter_upwards [g.fine,g.allow.eventually (eventually_ge_atTop 2000000000),
      g.wallOffset.left.abs.eventually (ge_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with i f l h
    rw [dist_comm]
    apply (dist_le_mag _ _).trans
    rw [bandAt,abs_of_pos (f.travel_pos _)]
    exact estimate f l (g.eq i) (w i).open_gate h
  have m := calibrated_unit g.box
  have y := (b.symm.trans q).unit (zero_lt_one.trans_eq m.symm)
  have p : Close ℱ (bandAt c X) (fun i => dir (Dock.weighted (X i) (s i)))
      (fun i => field (c i) (X i)) (pt truth Tangent.normal) :=
    y.change (fun _ => rfl) (fun i => unit_dir (calibrated_unit (within i))) (unit_dir m)
  apply p.replace_left
  filter_upwards [(j.down g).left.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with i a
  rw [Dock.weighted,dir_scale (neg_pos.mpr a),unit_dir (wallAxis_unit _ _)]

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
