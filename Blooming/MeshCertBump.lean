import Blooming.MeshCertStatic
import Blooming.RealizeFanAxes

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Trace (Flag)
open Filter Topology
open Angular.Fan (Axes)
open Cert.Ref (bounds)
open Cert.Ref.Panel (relative U pt eval)
open Realize (prototype arm i₀ members tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}

def outerList : List (Option Flag) :=
  [none,some .A,some .a,some .B,some .b,some .D,some .d,
    some .P,some .R,some .Z,some .E,some .G,some .T]

def nodeFace (j : Option Flag) (n : Nat) : Face n := j.map Sum.inl

def mark (r d h : Cert.Ref.X) : Cert.Ref.Pt :=
  let e := Cert.Ref.Tangent.edge
  let s := Cert.Ref.unit (Cert.Ref.plane .c).N
  Cert.V.scale r e + Cert.V.scale d (Cert.V.cross s e) + Cert.V.scale h s

def query (j : Option Flag) (r d h : Cert.Ref.X) : Bool :=
  let u := prototype j
  let q := Cert.Ref.unit (Cert.Ref.plane u).N
  let o := Cert.Ref.node (i₀ u) - Cert.Ref.O
  Cert.Expr.positive bounds (Cert.V.dot q (o - mark r d h))

def screen : Bool :=
  outerList.all (fun j => [788,831].all (fun r => [0,8].all (fun d =>
    [-(9/4096),0].all (fun h => query j r d h))))

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem clearance : screen = true := by decide +kernel

end
end Bloom.Plan.MeshCert
