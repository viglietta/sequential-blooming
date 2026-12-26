import Blooming.CornerFinishFrozen
import Blooming.CornerFinishMoved
import Blooming.CornerFinishAirTurn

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

namespace PostA

theorem separate (o : Chain.Bounds x)
    {k : Label} (u : k = some .P ∨ k = some .R ∨ k = some .C) :
    Separate x state .A (some .A, k) := by
  intro p hp y z hy hz mov still t _ hit
  have a := Chain.moved o hp hy mov t
  have b := Chain.frozen o hp (y:=z) (by rw [hz]; exact u) t
  rw [←stationary _ _ still t] at hit
  rw [hit] at a
  exact a.not_ge b

theorem clear (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Clear (X i) state .A := by
  filter_upwards [ready h box,Chain.limits h box,flight h box] with i q o g
  apply q
  intro k hk
  simp only [todo,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl
  · exact separate o (by decide)
  · exact separate o (by decide)
  · exact separate o (by decide)
  · exact g _ (by decide)
  exact g _ (by decide)

end PostA
end Finish
end
end Bloom.Plan.MeshCert
