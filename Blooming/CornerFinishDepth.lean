import Blooming.CornerFinishRest
import Blooming.CornerFinishStays
import Blooming.CornerFinishTouch

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}

namespace PostD

def covector : Code.Cut := ⟨1346,10000,643,0⟩
def forward (k : Fin 30) : Code.Pivot := ⟨k,covector⟩
def backward (k : Fin 30) : Code.Pivot := ⟨k,covector.opposite⟩

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem signs :
    (forward 9).check state .D (some .D) = true ∧
    (backward 9).check state .D (some .B) = true ∧
    (forward 12).check state .D (some .d) = true ∧
    (backward 12).check state .D none = true := by
  decide +kernel

theorem clear (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Clear (X i) state .D := by
  obtain ⟨w,b,t,f⟩ := signs
  have a : except v state .D (some .B) covector.real.neg (.inl 9) := by
    rw [← Code.Cut.neg]
    exact Code.Pivot.passed box b
  have l : except v state .D none covector.real.neg (.inl 12) := by
    rw [← Code.Cut.neg]
    exact Code.Pivot.passed box f
  have s := anchored_pair h box (by decide) (Code.Pivot.passed box w) a
    (anchored_path (by decide) (by decide)) (anchored_path (by decide) (by decide))
  have z := anchored_pair h box (by decide) (Code.Pivot.passed box t) l
    (anchored_path (by decide) (by decide)) (anchored_path (by decide) (by decide))
  filter_upwards [ready h box,s,z] with i g u r
  apply g
  intro k m
  simp only [todo,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact u
  exact r

end PostD

end Finish
end
end Bloom.Plan.MeshCert
