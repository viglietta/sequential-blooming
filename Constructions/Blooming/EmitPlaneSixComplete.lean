import Blooming.EmitPlaneSix

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact Compact.Emit Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open Search (Mode)
open Target (Wins)
noncomputable section

def Checked (x : MeshCert.Sample) := Nonempty (Witness x)
variable {c : ℚ} (pos : 0 < c) (lim : c ≤ limit)
    (geo : ∀ v, Checked (generated pos lim v))

include geo

theorem six_program : ∃ g : Word → Word, PolyTime g ∧
    ∀ i : NCLWord.Input, ∃ a : Witness (generated pos lim (fixed i)),
      a.supplied.word = g (original i) := by
  have f := ((output_fast c).via fixed transducer).emit
  obtain ⟨g,t,e⟩ := (Source.emit f).pair command_original
  refine ⟨g,t,fun i => ?_⟩
  obtain ⟨s⟩ := geo (fixed i)
  exact ⟨s,s.word.trans (e i).symm⟩

theorem six_reduction (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧
      ∀ w, ∃ n, ∃ d : Angular.Supplied (n+16), d.word = f w ∧ d.optimal ∧
        Nonempty (Plan.Shape (n:=n) d.drawing.solid) ∧
        d.sequence.length = n+17 ∧ ∀ mode, A w ↔ Wins d.drawing mode := by
  obtain ⟨g,fast,build⟩ := six_program pos lim geo
  obtain ⟨i,time,reach⟩ := Latch.fixed_source A h
  refine ⟨_,fast.comp time,fun w => ?_⟩
  obtain ⟨a,e⟩ := build (i w)
  exact ⟨_,a.supplied,e,a.optimal,⟨(generated pos lim (fixed (i w))).valid.table.shape⟩,
    (Plan.instructions_size _).2.1,fun mode => (reach w).trans (a.answer mode)⟩

theorem six_hard (mode : Mode) : Angular.Hard mode := by
  intro L h
  obtain ⟨f,t,r⟩ := six_reduction pos lim geo L h
  refine ⟨_,t,fun w => ?_⟩
  obtain ⟨_,d,e,o,_,_,a⟩ := r w
  exact ⟨_,d,e,o,a mode⟩

theorem six_bare (mode : Mode) : Target.Hard mode := by
  intro A h
  obtain ⟨f,t,r⟩ := six_reduction pos lim geo A h
  refine ⟨_,firstWord_polyTime.comp t,fun w => ?_⟩
  obtain ⟨n,d,e,_,_,_,a⟩ := r w
  refine ⟨_,d.drawing,?_,a mode⟩
  simpa only [Angular.Supplied.word,firstWord_pair,Function.comp_apply] using
    congrArg firstWord e

theorem complete_six : Angular.Goal ∧ Target.Goal :=
  ⟨fun m => ⟨Search.Binary.Turn.memberAngle m,six_hard pos lim geo m⟩,
   fun m => ⟨Search.Binary.Turn.member m,six_bare pos lim geo m⟩⟩

omit geo in
theorem complete_uniform (u : Uniform Checked) : Angular.Goal ∧ Target.Goal := by
  obtain ⟨b,p,l,h⟩ := u.apply
  exact complete_six p l (h b p le_rfl)

end
end Bloom.Plan.EmitPlane.Instrument.Forge
