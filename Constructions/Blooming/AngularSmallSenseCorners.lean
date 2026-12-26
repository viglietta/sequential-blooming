import Blooming.AngularSmallSenseGuard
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
open Still (seat ground)
open Pattern

theorem at_seat (x : Sample) (k : Fin 30) (hk : Past.Uses k (some .a)) :
    dot seat (x.ptAt k.val) = 1440 := by
  simpa [seat,nodeFace,Seed.half,Seed.row,EmitPlane.Support.capSeat,real] using hk.eq x

theorem at_ground (x : Sample) : dot ground (x.ptAt 4) = 0 := by
  have m : Past.Uses 4 none := by intro n;exact List.mem_cons_self
  simpa [ground,nodeFace,Seed.half,EmitPlane.Support.base,real] using m.eq x

theorem at_guard (x : Sample) (k : Fin 30) (hk : Past.Uses k (some .guard)) :
    dot (real x.seed.guard.1) (x.ptAt k.val) = (x.seed.guard.2:ℝ) := hk.eq x

theorem a4 : Past.Uses 4 (some .a) :=
  fun _ => List.mem_cons_of_mem _ List.mem_cons_self
theorem a22 : Past.Uses 22 (some .a) :=
  fun _ => List.mem_cons_of_mem _ List.mem_cons_self
theorem w4 : Past.Uses 4 (some .guard) :=
  fun _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
theorem w22 : Past.Uses 22 (some .guard) := fun _ => List.mem_cons_self

set_option maxHeartbeats 600000
include h

theorem corner4 : Close ℱ (precision X) (fun i => (X i).ptAt 4)
    (fun i => Trial.ev (Forge.command (c i) (X i).input) (Trial.base (c i) (X i).input) Correct.V0)
    (pt v Tangent.D4) := by
  have m := (Close.const ℱ (precision X) ground).on_cramer (Close.const _ _ seat) h.wall_close
    (Near.const _ _ 0) (Near.const _ _ 1440) h.offset_close (Still.pair v h.box).1
    (K:=fun i => (X i).ptAt 4) (fun i => at_ground (X i)) (fun i => at_seat (X i) 4 a4)
    (fun i => at_guard (X i) 4 w4)
  refine m.change (fun _ => rfl) (fun i => ?_) ?_
  · obtain ⟨a,b,_,_,d,e⟩ := Still.fixed (Trial.base (c i) (X i).input) (Forge.command (c i) (X i).input)
    rw [Correct.V0,Still.eval_meet,a,b,d,e,Trial.knob]
  have y := Still.line v
  exact Still.inter (Still.pair v h.box).1 y.2.1 y.1 y.2.2.2.1

theorem low_offset : Near ℱ (precision X) (fun i => ((X i).seed.lower:ℝ))
    (fun i => (Forge.command (c i) (X i).input .low:ℝ)) 0 := by
  refine (Near.same (precision X) (h.knob_near .low).left).change (fun i => ?_) (fun _ => rfl) rfl
  rw [h.eq i]
  rfl

theorem corner22 : Close ℱ (precision X) (fun i => (X i).ptAt 22)
    (fun i => Trial.anchor (c i) (X i).input)
    (pt v (Tangent.trim Tangent.D4)) := by
  have m := (Close.const ℱ (precision X) seat).on_cramer h.wall_close h.axis_probe
    (Near.const _ _ 1440) h.offset_close h.low_offset (Still.pair v h.box).2
    (K:=fun i => (X i).ptAt 22) (fun i => at_seat (X i) 22 a22) (fun i => at_guard (X i) 22 w22)
    (fun i => (Past.cap_points (X i)).1)
  refine m.change (fun _ => rfl) (fun i => ?_) ?_
  · obtain ⟨a,_,_,_,d,_⟩ := Still.fixed (Trial.base (c i) (X i).input) (Forge.command (c i) (X i).input)
    rw [Trial.anchor,Trial.pointA,Correct.cap,Still.eval_meet,a,d,Trial.knob,Trial.knob,Trial.lifted]
  have y := Still.tipSeat v h.box
  exact Still.inter (Still.pair v h.box).2 y.1 y.2.1 y.2.2

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
