import Blooming.SearchSource

namespace Bloom.Search.Binary
open Complexity ConvexUnfolding.SectionE.RegisteredPairMaps

theorem prompt_time (mode : Mode) :
    PolyTime (fun p => prompt mode (firstWord p) (secondWord p)) :=
  Local.prompt_from_source
    (Gen.actual.via firstWord ((Gen.Fast.self (fun z => z)).call firstWord_polyTime)) mode

theorem upper (P : RealProcedure) (mode : Mode) : Target.Member mode :=
  Local.upper P mode (prompt_time mode)

theorem both_modes (P : RealProcedure) : Target.Member .weak ∧ Target.Member .strict :=
  ⟨upper P .weak,upper P .strict⟩

end Bloom.Search.Binary
