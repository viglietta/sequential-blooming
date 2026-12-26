import Blooming.CornerApproachNear
import Blooming.CornerApproachQuiet
import Blooming.CornerApproachSeam
import Blooming.CornerApproachB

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
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Transit
variable {p : ClockAt x}

namespace GateC

theorem cleared (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ p, Fixed (X i) state p → TipsAt (X i) p .C → Safe (X i) p .C := by
  filter_upwards [Realize.members hints (fun u i => real u (X i) state .C)
      (fun u t => transfer u h box (by decide) (verified u t)),
    short h box (by decide) (by decide) smallTests.1, slanted h box]
      with i l a b p q tips
  apply reduce q (by decide) l
  intro k m
  have tests : ∀ k ∈ residual hints .C,
      (k.1 = some .C ∧ (early state k.2 = true ∨ k.2 = some .Z)) ∨
      k = (some .T,some .a) ∨ (k.1 = some .Q ∧ (k.2 = some .a ∨ k.2 = some .B)) :=
    by decide +kernel
  rcases tests k m with ⟨g,z⟩ | rfl | ⟨w,f⟩
  · intro y v hy hz mov _ t pos
    exact clear_lift (carryC q rfl rfl (hy.trans g)) mov
      (confined q rfl (quietC _) (z:=v) (by rw [hz]; exact z)) t pos
  · exact avoid b q
  have u : k = (some .Q,k.2) := Prod.ext w rfl
  rw [u]
  exact remote a q tips f

end GateC

namespace GateR

theorem cleared (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ p, Fixed (X i) state p → TipsAt (X i) p .R → Safe (X i) p .R := by
  filter_upwards [Realize.members hints (fun u i => real u (X i) state .R)
      (fun u t => transfer u h box (by decide) (verified u t)),
    short h box (by decide) (by decide) smallTests.2.1, quietR h box,Chain.ordered h box]
      with i l a b o p q tips
  apply reduce q (by decide) l
  intro k m
  have tests : ∀ k ∈ residual hints .R,
      ((k.1 = some .C ∨ k.1 = some .R) ∧ (early state k.2 = true ∨ k.2 = some .Z)) ∨
      (k.1 = some .Q ∧ (k.2 = some .a ∨ k.2 = some .B)) := by decide +kernel
  rcases tests k m with ⟨g,z⟩ | ⟨w,f⟩
  · intro y v hy hz mov _ t pos
    exact clear_lift (carryR o q rfl rfl (y:=y) (by rw [hy]; exact g)) mov
      (confined q rfl b (z:=v) (by rw [hz]; exact z)) t pos
  have u : k = (some .Q,k.2) := Prod.ext w rfl
  rw [u]
  exact remote a q tips f

end GateR
end Transit
end Finish
end
end Bloom.Plan.MeshCert
