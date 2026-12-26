import Blooming.EmitPlaneResponse
import Blooming.AngularSmallSenseStill

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Cert.Ref Cert.Ref.Tangent
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Trend
variable (g : Trend ℱ c X v)
include g

theorem root_near (j : Param) :
    Near ℱ (fun i => Scale.nu (cap (X i).input) (X i).t)
      (fun i => Trial.base (c i) (X i).input j) (fun _ => Reference.truth j)
      (Reference.truth j) :=
  g.reference Reference.at_root.1 stationary j

theorem truth_eq [ℱ.NeBot] : v = Reference.truth :=
  funext fun j => tendsto_nhds_unique (g.root j) (g.root_near j).left

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
