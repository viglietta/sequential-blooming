import Blooming.AngularSmallSenseResidual
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

variable {w : Compact.Emit.Fixed} {z : ℚ}

theorem strong_output (z : ℚ) (w : Compact.Emit.Fixed) : Strong (Forge.output z w) :=
  strong (b:=raw z w (Forge.settings z w (Forge.command z w)))
    (p:=Instrument.digits z w) (by unfold Instrument.digits Instrument.demand;omega) (Forge.range z w _).near

theorem norm_output (z : ℚ) (w : Compact.Emit.Fixed) :
    let b := Forge.output z w
    let p := Instrument.digits z w
    Normalized (real b.R) p ∧ Normalized (real b.D) p ∧ Normalized (real b.S) p ∧
    Normalized (front b) p :=
  Round.all (raw z w (Forge.settings z w (Forge.command z w))) (Instrument.digits z w) (Forge.range z w _).near

def side (x : PhysicalTest.Point) := cross (U x .c) (arm x)

private theorem depth (x : PhysicalTest.Point) (g : Cert.Brackets Cert.Ref.bounds x) :
    Spatial.sq (side x) = 1 := by
  rw [side,swing_cross,child_one g,arm,Panel.unitE,Panel.perpendicular]
  norm_num

theorem directions (z : ℚ) (w : Compact.Emit.Fixed) :
    let b := Forge.output z w
    let x := Trial.base z w
    dir (real b.R) = arm x ∧ dir (real b.D) = side x ∧ dir (real b.S) = U x .c ∧
    dir (front b) = U x .C := by
  let b := Forge.output z w
  let x := Trial.base z w
  have h := strong_output z w
  have r : 0 < (b.rScale:ℝ) := by change 0 < ((Forge.output z w).rScale:ℝ);linarith only [h.1.r]
  have s : 0 < (b.sScale:ℝ) := by change 0 < ((Forge.output z w).sScale:ℝ);linarith only [h.1.s]
  have t : 0 < (b.cScale:ℝ) := by change 0 < ((Forge.output z w).cScale:ℝ);linarith only [h.2]
  have a : real b.R = (b.rScale:ℝ) • real EmitPlane.Support.fixedE := transport_smul _ _
  have u : (b.u:ℝ) = x .u := rfl
  have e : real b.S = (b.sScale:ℝ) • baseVec (x .u) := by
    rw [Seed.S,transport_smul,base_eq,u]
  have j : dir (real b.R) = arm x := by rw [a,dir_scale r,(start x).1]
  have k : dir (real b.S) = U x .c := by rw [e,dir_scale s,(start x).2.1]
  refine ⟨j,?_,k,?_⟩
  · obtain ⟨m,h₁,h₂⟩ := depth_scale h
    change dir (real b.D) = side x
    change real b.D = _ at h₂
    rw [h₂,dir_scale h₁,e,a,left_scale,cross_smul,dir_scale s,dir_scale r]
    have p := unit_dir (depth x (Forge.agent_ok z w))
    have g : side x = cross (dir (baseVec (x .u))) (dir (real EmitPlane.Support.fixedE)) := by rw [side,(start x).1,(start x).2.1]
    rw [g] at p
    have dd (a b : V) : cross (dir a) (dir b) = (1/mag a) • ((1/mag b) • cross a b) := by rw [dir,dir,left_scale,cross_smul]
    rw [dd,
      dir_scale (one_div_pos.mpr (mag_pos (unit x (Forge.agent_ok z w)).2.1)),
      dir_scale (one_div_pos.mpr (mag_pos (unit x (Forge.agent_ok z w)).1))] at p
    rw [g,dd]
    exact p
  change dir (front b) = U x .C
  rw [front,transport_smul,dir_scale t,(start x).2.2]
  rfl

end
end Bloom.Plan.MeshCert.Accuracy
