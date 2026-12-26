import Blooming.PanelList
import Blooming.MeshCertLimit
import Blooming.PanelPrefix
import Blooming.RealizeFanTravel
import Blooming.PanelRoute

namespace Bloom.Realize.Skyline
noncomputable section
open Spatial Spatial.Panel.Strip
open Trace (Flag)
open Cert.Ref
open Cert.Ref.Panel (eval delta pt relative)
open Filter Topology
open PhysicalTest (Point)
open Plan.MeshCert (mark atMark)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

structure Slab where
  x : ℤ
  y : ℤ
  z : ℤ
  cut : ℤ

def closeBy (r : Bool) (j : Option Flag) :=
  !r && [some Flag.a,some .B].contains j

def lit (r : Bool) (j : Option Flag) := if closeBy r j then [29] else light

def occupied : Option Flag → Slab
  | none    => ⟨100,100,-10,4200⟩
  | some .A => ⟨100,35,-8,7800⟩
  | some .a => ⟨-100,100,-100,-93000⟩
  | some .B => ⟨-100,100,-100,-93000⟩
  | some .b => ⟨-100,100,-20,-114000⟩
  | some .D => ⟨100,-100,-100,-260000⟩
  | some .d => ⟨100,-100,-51,-120000⟩
  | some .E => ⟨-100,100,20,-9000⟩
  | some .G => ⟨100,27,-20,-150⟩
  | _ => ⟨100,100,100,80000⟩

def deployed : Option Flag → Slab
  | none    => ⟨100,100,-10,7000⟩
  | some .A => ⟨100,100,-10,10000⟩
  | some .a => ⟨-37,100,-5,-1100⟩
  | some .B => ⟨-44,100,-3,-15000⟩
  | some .b => ⟨-100,100,-20,-100000⟩
  | some .D => ⟨100,100,-100,-210000⟩
  | some .d => ⟨100,100,-54,-67000⟩
  | some .E => ⟨-55,100,0,-17000⟩
  | some .G => ⟨100,100,-27,0⟩
  | _ => ⟨100,100,100,80000⟩

def choose (r : Bool) := if r then deployed else occupied

def rel : Cert.Ref.Pose
  | .B | .b | .d | .E | .C | .c => some 1
  | _ => none

def z (r : Bool) (j : Flag) : ℝ :=
  if (if r then Route.release else Route.work) j then 1 else 0
def setQ (r : Bool) : Cert.Ref.Pose := fun _ => some (if r then 1 else stop)
def step (r : Bool) (x : Pt) := event rel (event (setQ r) x .c) .C
def pathOut (j : Option Flag) : List Flag := (j.map Pattern.fixedRoute).getD []
def land (j : Option Flag) (i : Nat) :=
    ((reducePath (pathOut j)).reverse).foldl (event rel)
      (corner (if i = 24 then 17 else i))

def score (b : Slab) (x : Pt) : X :=
    Cert.V.dot ⟨.integer b.x,.integer b.y,.integer b.z⟩ (x-O) - .integer b.cut

def nearList : List (Option Flag) := [some .P,some .Z,some .R]

def regular (mode : Bool) (j : Option Flag) :=
  (rim j).all fun i => Cert.Expr.positive bounds (-score (choose mode j) (land j i))

def takeoff (mode : Bool) (j : Option Flag) : Bool :=
  (lit mode j).all (fun i => Cert.Expr.positive bounds (score (choose mode j) (step mode (corner i))-2)) &&
  [788,831].all (fun r => [0,8].all (fun d => [-(9/4096),0].all (fun h =>
    Cert.Expr.positive bounds (score (choose mode j) (step mode (O + mark r d h))-2))))

set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

theorem lands : ∀ mode, ∀ j ∈ beyond, j ∉ nearList → regular mode j = true := by decide +kernel

theorem rises : ∀ mode, ∀ j ∈ beyond, takeoff mode j = true := by decide +kernel

end
end Bloom.Realize.Skyline
