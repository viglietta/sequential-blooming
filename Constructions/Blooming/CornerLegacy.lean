import Blooming.CornerLegacyLies
import Blooming.CornerLegacyProduced

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane Filter Topology
open Cert.Ref (bounds plane Plane node O base)
open Cert.Ref.Panel (relative U pt eval)
open Cert (realRoot)
open Realize (arm tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past

open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (transport_add transport_smul transport_sub)
variable {k : Fin 30}

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem Limits.legacy (s : Limits ℱ X v) (box : Cert.Brackets bounds v) :
    Realize.Legacy ℱ (fun i => (X i).specimen) v := by
  refine ⟨?_,?_,s.normal (.inl rfl),s.normal (.inr rfl)⟩
  · intro j h
    let i : Fin 24 := ⟨j,h⟩
    change Tendsto (fun z => (X z).ptAt i.val) ℱ (𝓝 (relative v i.val))
    have u := Generated.result (j:=i.val) (k:=⟨i.val,by omega⟩) box i.isLt
      (lies box i) (s.produced s.tipE s.tipA s.tipC i)
    exact u
  · change Tendsto (fun z => (X z).ptAt 24) ℱ (𝓝 (relative v 17))
    exact Generated.result (j:=17) (k:=24) box (by decide) (lies box 17) s.extra

theorem Limits.uniform (s : Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Realize.Uniform ((X i).specimen) :=
  Sample.uniform box s.align (s.legacy box) s.time s.cot s.csc

end Past
end
end Bloom.Plan.MeshCert
