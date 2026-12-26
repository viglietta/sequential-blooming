import Blooming.BitMachineChoose
import Blooming.UniformSignService

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)
open Radical.Uniform (Scalar Dictionary)
variable {A B C X Y : Type} {w : X → Word} {v : Y → Word} {l : X → List ℚ}
open Polynomial
noncomputable section

variable {q : X → List Test} {tag : RowTag q}

theorem Rows.solve (r : Rows w q tag l) (d : Dictionary w l) :
    Can w (fun x => (Sentence.combine (q x)).succeeds = true) := by
  apply Can.change _ (fun x => (menu (q x) (fun i => r.gates ⟨x,i⟩)).symm)
  refine r.choose d id (Fast.self _) (fun x p => ∃ b, Cand (q x) b ∧
    Turn.witness (rootProbe p b) (q x)) ?_
  intro Y v f link p a hp
  refine r.choose d f link (fun y b => Turn.witness (rootProbe (p y) b) (q (f y))) ?_
  intro Z u g path b c hb
  have read := link.via g path
  have dict := Fast.via d (fun z => f (g z)) read
  exact r.witness sign_access d (fun z => f (g z)) read
    ((a.via g path).probe c sign_access dict)
    (fun z => probe_deg (hp (g z)) (hb z))

end
end Bloom.Search.Binary.Turn
