import Blooming.AngularSmallSenseCramer
import Blooming.EmitPlaneNear
import Blooming.EmitPlaneTerminal
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

namespace Trend
variable (h : Trend ℱ c X v)
open Forge.Static (charge strip_eq along level)

abbrev targetW (z : ℚ) (w : Compact.Emit.Fixed) :=
  Trial.ev (Forge.command z w) (Trial.base z w) Correct.W

theorem row_exact (z : ℚ) (w : Compact.Emit.Fixed) :
    let b := Forge.output z w
    b.guard = (b.S - (Forge.command z w .r) • b.R - (Forge.command z w .d) • b.D,
      Forge.command z w .offset) := by
  let b := Forge.output z w
  have a (f : Ridge → ℚ) : charge b f (Instrument.size w) = Forge.total z w f := by
    rw [charge,List.take_of_length_le List.length_finRange.le];rfl
  have m : b.κ = step z w ^ 3 := by
    change step z w * step z w * step z w = _
    ring
  change b.guard = _
  rw [Seed.guard,strip_eq _ _ le_rfl,a,a,a,m]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add,Forge.command]
    change b.S + Forge.total z w along • b.R - Forge.total z w Ridge.mass • b.D +
      (step z w ^ 3) • b.R = b.S - (-Forge.total z w along - step z w ^ 3) • b.R -
        Forge.total z w Ridge.mass • b.D
    module
  rfl

include h

theorem raw_weight (i : α) :
    real (X i).seed.guard.1 =
      (X i).axes.S - (Forge.command (c i) (X i).input .r:ℝ) • (X i).axes.R -
        (Forge.command (c i) (X i).input .d:ℝ) • (X i).axes.D := by
  let b := (X i).seed
  change real b.guard.1 = real b.S - _ • real b.R - _ • real b.D
  have e : b = _ := h.eq i
  rw [e,row_exact,transport_sub,transport_sub,transport_smul,transport_smul]

theorem raw_offset (i : α) : (X i).seed.guard.2 = Forge.command (c i) (X i).input .offset := by
  rw [h.eq i,row_exact]

theorem wall_close : Close ℱ (precision X) (fun i => real (X i).seed.guard.1)
    (fun i => targetW (c i) (X i).input) (U v .c) := by
  have a := h.axis_S.sub (h.axis_R.smul (Near.same (precision X) (h.knob_near .r).left))
  have y := a.sub (h.axis_D.smul (Near.same (precision X) (h.knob_near .d).left))
  exact y.change (fun i => (h.raw_weight i).symm)
    (fun i => (Still.wall _ _).symm) (by simp)

theorem offset_close : Near ℱ (precision X) (fun i => ((X i).seed.guard.2:ℝ))
    (fun i => (Forge.command (c i) (X i).input .offset:ℝ)) 0 :=
  (Near.same (precision X) (h.knob_near .offset).left).change
    (fun i => congrArg (fun q : ℚ => (q:ℝ)) (h.raw_offset i).symm) (fun _ => rfl) rfl

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
