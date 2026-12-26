import Blooming.DecisionTrace

namespace Bloom.Search.Binary
open Bridge Complexity

theorem realProcedure_iff :
    Nonempty RealProcedure ↔ TapeSpace.InPSPACE Disjunction := by
  constructor
  · rintro ⟨r⟩
    have eq : (fun w => r.answer w = true) = Disjunction :=
      funext fun w => propext (r.spec w)
    rw [← eq]
    exact Cycle.space (L:=r.answer) r.init_time r.step_time
      (PolynomialBound.power r.c r.k) r.trace
  · intro h
    obtain ⟨boot,step,answer,c,k,a,b,t,s⟩ := Tape.checkpoints h
    exact ⟨⟨boot,step,answer,c,k,a,b,t,s⟩⟩

theorem upper_of_space (real : TapeSpace.InPSPACE Disjunction) (mode : Mode) :
    Target.Member mode := by
  obtain ⟨r⟩ := realProcedure_iff.mpr real
  exact upper r mode

theorem both_of_space (real : TapeSpace.InPSPACE Disjunction) :
    Target.Member .weak ∧ Target.Member .strict :=
  ⟨upper_of_space real .weak,upper_of_space real .strict⟩

end Bloom.Search.Binary
