import Blooming.CornerStartRoute
import Blooming.CornerStartLimit

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

variable {x : Sample}
open Angular.Fan (normal endNormal)

open Cert.Ref (bounds node O stop Kc)
open Cert.Ref.Panel (pt U eval relative)
open Realize (tend_dot tend_cross arm smallTurn cotan)

end Start

theorem Past.Limits.start (g : Past.Limits ℱ X v) (box : Cert.Brackets Cert.Ref.bounds v) :
    ∀ᶠ i in ℱ, Route.Turns (register (X i).input) (X i).specimen.body.motion.Strict
      (Route.foldedBits (register (X i).input)) Route.first Route.pre :=
  (Start.control g box).mono fun _ h => h.strict

end
end Bloom.Plan.MeshCert
