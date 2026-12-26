import Blooming.CornerFinishPayload
import Blooming.CornerFinishFacing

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
namespace Chain
open Past (Front sumAt blendAt)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem no_contact (o : Order x) {k : Key} (l : k ∈ PostP.todo) :
    Separate x PostP.state .P k := by
  have e : (k.1 = some .P ∨ k.1 = some .R ∨ k.1 = some .C) ∧
      (k.2 = none ∨ k.2 = some .A ∨ k.2 = some .Z) := by
    simp only [PostP.todo,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro p hp y z hy hz mov _ t pos hit
  obtain ⟨v,r,c,g⟩ := payload o hp (y:=y) (by rw [hy];exact e.1)
  have a := still hp o (y:=z) (by rw [hz];exact e.2)
  have h : ((body x).hinge (idxP x)).act 0 v ≠ ((body x).hinge (idxP x)).act 1 v := by
    intro f
    apply mov
    rw [g,g]
    exact f
  have y := (out (i:=idxP x) r c pos).2 h
  rw [g t] at hit
  exact y.not_ge ((congrArg (dot ((body x).plane (idxP x).succ)) hit).trans_le a)

theorem launch (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Clear (X i) PostP.state .P := by
  filter_upwards [ordered h box,PostP.ready h box] with i o q
  exact q (fun _ z => no_contact o z)

end Chain
end Finish
end
end Bloom.Plan.MeshCert
