module

public import ConvexUnfolding.Nets.FixedSupport.FixedReferenceSupports
public import ConvexUnfolding.Nets.Body.Interface

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Theorem A in the vocabulary of the constructor interface

`fixed_supports_of_theoremABox`: if a relief satisfies the interface predicate
`Interface.InTheoremABox T relief ξ` (CON's `ReliefSpec` provides exactly this
on valid words), then the actual inherited fixed output for that relief satisfies
the full Theorem A conclusion `FixedSupports`. `fixed_supports_of_reliefSpec`
specialises to a relief rule with `Interface.ReliefSpec`.

Nothing new is proved about geometry here; this is a restatement for the consumers
. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram

theorem fixed_supports_of_theoremABox (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env)
    (T : Nat) (relief : Nat → Rat) (xi : Rat) (hbox : Interface.InTheoremABox T relief xi)
    (out : List EFacet) (hh : history (MacroCircuitLift.facets env) (fixedActions relief)=some out) :
    FixedSupports out := by
  obtain ⟨t0,t1,t2,eps,hb⟩ := hbox
  exact fixed_supports_of_box env hrun relief (T:Rat) t0 t1 t2 eps xi hb out hh

theorem fixed_supports_of_reliefSpec (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env)
    (relief : Nat → Nat → Rat → Nat → Rat) (hspec : Interface.ReliefSpec relief)
    (x : Interface.W) (src : ConvexUnfolding.BinarySource.Source)
    (hx : ConvexUnfolding.BinarySource.parse x=some src) (xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1)
    (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (relief (Interface.srcN x) (Interface.srcT x) xi))=some out) :
    FixedSupports out :=
  fixed_supports_of_theoremABox env hrun (Interface.srcT x) _ xi (hspec x src hx xi hxi0 hxi1) out hh

end ConvexUnfolding.SectionI.FixedSupportCompletion
