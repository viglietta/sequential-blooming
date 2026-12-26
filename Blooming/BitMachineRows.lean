import Blooming.UniformSignLocal
import Blooming.RealSpaceExact

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace

def Can {X : Type} (w : X → Word) (p : X → Prop) : Prop :=
  ∃ L : Complexity.Language, TapeSpace.InPSPACE L ∧ ∀ x, L (w x) ↔ p x

variable {X : Type}

abbrev Ref (q : X → List Test) := (x : X) × Fin (q x).length
abbrev RowTag (q : X → List Test) := (x : X) → Fin (q x).length → Word

def rowWord {q : X → List Test} (w : X → Word) (tag : RowTag q) (a : Ref q) :=
  pairWords (w a.1) (tag a.1 a.2)

def condAt (u : Test) (j : Nat) : Check × P := u.gate[j]?.getD (.zero,P.z)

def checkCode : Check → Word
  | .zero => []
  | .neg => [false]
  | .pos => [true]

structure Rows (w : X → Word) (q : X → List Test) (tag : RowTag q) (l : X → List ℚ) : Prop where
  generate : Fast w (fun x => encodeList ((List.finRange (q x).length).map (tag x)))
  small : ∀ a : Ref q, ((q a.1).get a.2).small
  gates : ∀ a : Ref q, ((q a.1).get a.2).gate.length ≤ 14
  strict : Bit (rowWord w tag) (fun a => ((q a.1).get a.2).strict)
  length : Len (rowWord w tag) (fun a => ((q a.1).get a.2).gate.length)
  check : ∀ j : Nat, j < 14 →
    Fast (rowWord w tag) (fun a => checkCode (condAt ((q a.1).get a.2) j).1)
  value : ∀ i : Nat, i ≤ 16 → Radical.Uniform.Scalar (rowWord w tag)
    (fun a => ((q a.1).get a.2).value.code.get i) (fun a => l a.1)
  gate : ∀ j : Nat, j < 14 → ∀ i : Nat, i ≤ 16 → Radical.Uniform.Scalar (rowWord w tag)
    (fun a => (condAt ((q a.1).get a.2) j).2.code.get i) (fun a => l a.1)

end Bloom.Search.Binary.Turn
