import Blooming.PanelMotionReady
import Blooming.CornerApproach
import Blooming.CornerFinish
import Blooming.CornerExit
import Blooming.AngularSmallSenseReverse
import Blooming.Linear

namespace Bloom
open Plan.EmitPlane.Instrument Plan.MeshCert.Accuracy
open Compact Compact.Emit
open Search (Mode)
open Target (Wins)
open Filter Topology

namespace Plan.EmitPlane.Instrument.Forge

theorem verified : Uniform Checked := by
  apply Stable.uniform
  intro c X g
  have last : Stable FinalOK := endgame.stable
  filter_upwards [four.eventual g, flights.eventual g, start_ok.eventual g,
    entry_pair Motion.arrival g, exit_ok g, last g, through_stable g,
    continue_stable g, reverse_verified g] with i q w s m n k h v u
  exact assemble q w s m.1 n k h m.2 v u

end Plan.EmitPlane.Instrument.Forge

theorem blooming_reduction (A : Complexity.Language) (h : Bridge.TapeSpace.InPSPACE A) :
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ w, ∃ n, ∃ d : Angular.Supplied (n+16), d.word = f w ∧ d.optimal ∧
        Nonempty (Plan.Shape (n:=n) d.drawing.solid) ∧
        d.sequence.length = n+17 ∧ ∀ mode, A w ↔ Wins d.drawing mode := by
  obtain ⟨b,p,l,t⟩ := Forge.verified.apply
  exact Forge.six_reduction p l (t b p le_rfl) A h

theorem blooming_complete : Angular.Goal ∧ Target.Goal :=
  Forge.complete_uniform Forge.verified

theorem complete_turns (mode : Mode) : Target.Complete mode :=
  blooming_complete.2 mode

theorem blooming_spectrum (v : Compact.Emit.Fixed) :
    ∃ d : Angular.Supplied (Compact.hinges v.G v.a v.b),
      d.optimal ∧ d.index = Compact.selector v.G v.a v.b ∧
      Nonempty (Plan.Shape (n:=Logic.N (register v)) d.drawing.solid) ∧
      ∀ mode k, Compact.Meter v.G v.a v.b d.drawing.solid mode k ↔
        (∃ l, Count (Compact.reversal v.G) (fun _ _ => 1) v.a v.b l ∧ l+2 ≤ k) ∧
          k % 2 = 1 := by
  obtain ⟨b,p,l,t⟩ := Forge.verified.apply
  obtain ⟨a⟩ := t b p le_rfl v
  exact ⟨a.supplied,a.optimal,rfl,⟨(Forge.generated p l v).valid.table.shape⟩,
    Compact.physical v.G v.a v.b v.ha v.hb a.block a.forward⟩

end Bloom
