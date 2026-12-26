import Results
import Lean.Util.FoldConsts

set_option maxHeartbeats 85000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut pending : List Name := []
  let mut localCount : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if [`Angles, `Bloom, `BloomBuild, `BloomClimb, `BloomDecode, `BloomFields, `BloomGeometry, `BloomLogic, `BloomNecessity, `BloomPoints, `BloomRay, `BloomRead, `BloomRecord, `BloomSampling, `BloomSupport, `BloomSurface, `BloomSyntax, `BloomTotal, `BloomTree, `BloomValid, `BloomVertex, `BloomZone, `Blooming, `Bridge, `EndAccess, `EndLayers, `EndSolve, `EndSpace, `FlatNet, `MotionResults, `OnceTotal, `Pause, `TurnIntervals, `ZeroLists, `OnceStops, `SequentialCounts, `Results, `SampleCost, `SampleData, `SampleEnum, `SampleOrder, `SampleSigns, `SingleCut].any (·.isPrefixOf m) then
      for x in md.constNames do
        if let some (.thmInfo _) := env.find? x then
          localCount := localCount + 1
          pending := x :: pending
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let x := pending.head!
    pending := pending.tail
    if seen.contains x then continue
    seen := seen.insert x
    if let some decl := env.find? x then
      if let .axiomInfo _ := decl then
        axioms := axioms.insert x
        unless [`propext, `Classical.choice, `Quot.sound].contains x do
          throwError "Unapproved axiom {x}"
      for d in decl.getUsedConstantsAsSet do
        if !seen.contains d then pending := d :: pending
    else throwError "Missing declaration {x}"
  logInfo m!"Checked {localCount} theorem declarations and {seen.size} dependencies. Axioms {axioms.toList}"

#print axioms Bloom.Results.theorem_one
#print axioms Bloom.Results.theorem_two
#print axioms Bloom.Results.theorem_three
#print axioms Bloom.Results.input_checks
#print axioms Bloom.Results.reject_invalid
#print axioms Bloom.Results.shortest_blooming_output
#print axioms Bloom.Results.companion_71
#print axioms Bloom.Results.companion_family
#print axioms Bloom.Results.once_hard_with_bounded_leaves
#print axioms Bloom.Results.uninterrupted_hard_with_bounded_leaves
#print axioms Bloom.Results.admission_exact
#print axioms Bloom.Results.theorem_one_exact
#print axioms Bloom.Results.theorem_two_exact
#print axioms Bloom.Results.theorem_three_exact
#print axioms Bloom.Results.reject_invalid_exact
#print axioms Bloom.Results.extra_moves_hard
#print axioms Bloom.Results.companion_family_exact
