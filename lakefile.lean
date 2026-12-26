import Lake
open Lake DSL

package SequentialBlooming where
  moreLeanArgs := #["-j1"]

lean_lib Mathlib where
  srcDir := "Vendor"
  globs := #[.submodules `Mathlib]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

lean_lib Support where
  srcDir := "Vendor"
  globs := #[
    .andSubmodules `Aesop, .submodules `Batteries, .submodules `ImportGraph,
    .andSubmodules `LeanSearchClient, .andSubmodules `Plausible,
    .submodules `ProofWidgets, .andSubmodules `Qq]

lean_lib Barish where
  srcDir := "Vendor"
  globs := #[.submodules `Complexity, .submodules `ConvexUnfolding]

lean_lib Foundations where
  srcDir := "Foundations"
  globs := #[.submodules `Bloom]

lean_lib Constructions where
  srcDir := "Constructions"
  globs := #[.submodules `Blooming]

@[default_target]
lean_lib Proof where
  srcDir := "Proof"
  globs := #[
    .one `Angles,
    .one `BloomBuild,
    .one `BloomClimb,
    .one `BloomDecode,
    .one `BloomFields,
    .one `BloomGeometry,
    .one `BloomLogic,
    .one `BloomNecessity,
    .one `BloomPoints,
    .one `BloomRay,
    .one `BloomRead,
    .one `BloomRecord,
    .one `BloomSampling,
    .one `BloomSupport,
    .one `BloomSurface,
    .one `BloomSyntax,
    .one `BloomTotal,
    .one `BloomTree,
    .one `BloomValid,
    .one `BloomVertex,
    .one `BloomZone,
    .one `EndAccess,
    .one `EndLayers,
    .one `EndSolve,
    .one `EndSpace,
    .one `FlatNet,
    .one `MotionResults,
    .one `OnceTotal,
    .one `Pause,
    .one `TurnIntervals,
    .one `ZeroLists,
    .one `OnceStops,
    .one `SequentialCounts,
    .one `SampleCost,
    .one `SampleData,
    .one `SampleEnum,
    .one `SampleOrder,
    .one `SampleSigns]

@[default_target]
lean_lib SequentialBlooming where
  globs := #[
    .submodules `Bridge,
    .one `Results,
    .submodules `SingleCut]

@[default_target]
lean_lib Audit
