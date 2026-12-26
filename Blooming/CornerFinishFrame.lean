import Blooming.CornerFinishChain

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

def axis : V := (-2,0,15)
def edge (u : V) := cross u axis
def roof : V := (-1,2,0)
def tilt : V := (100,0,47)
def price (u y : V) := 505*dot axis y-1594*dot (edge u) y
def Thin (u : V) := dot u axis = 0

variable {u w : V}

theorem resolve (p : Thin u) (a : Spatial.sq u = 1) (y b : V) (h : dot u y = 0) :
    229*dot b y = dot b axis * dot axis y + dot b (edge u) * dot (edge u) y := by
  have e : Spatial.sq u*229*dot b y =
      dot b (edge u)*dot (edge u) y +
      dot u y*(229*dot b u-dot u axis*dot b axis) +
      dot axis y*(Spatial.sq u*dot b axis-dot u axis*dot b u) +
      dot u axis*dot u axis*dot b y := by
    simp only [Spatial.sq,dot,edge,axis,cross]
    ring
  unfold Thin at p
  rw [p,h,a] at e
  linarith only [e]

theorem sign {y : V} (p : Thin u) (q : Thin w) (a : Spatial.sq u = 1)
    (b : dot w (edge u) < 0) (h : dot u y = 0) (t : dot w y ≤ 0) :
    0 ≤ dot (edge u) y := by
  have e := resolve p a y w h
  unfold Thin at q
  rw [q,zero_mul,zero_add] at e
  by_contra! v
  linarith only [e,t,mul_pos_of_neg_of_neg b v]

def Tilt (u : V) := -3188 < 505 * dot roof (edge u)

theorem gain {y : V} (p : Thin u) (q : Thin w) (a : Spatial.sq u = 1)
    (b : dot w (edge u) < 0) (m : Tilt u) (h : dot u y = 0) (t : dot w y ≤ 0) :
    2*price u y ≤ 505*229*dot roof y := by
  have e := resolve p a y roof h
  rw [show dot roof axis = 2 by norm_num [dot,axis,roof]] at e
  unfold price
  unfold Tilt at m
  linarith only [e,mul_le_mul_of_nonneg_right m.le (sign p q a b h t)]

theorem project (x : V) : price Start.H x = 229*dot tilt x := by
  simp [price,edge,Start.H,axis,cross,dot,tilt]
  ring

theorem comm (z : cross w axis = 0) (x : V) : turn w 1 (edge x) = edge (turn w 1 x) := by
  have e (t : V) : edge (cross w t) = cross w (edge t) := by
    have h : edge (cross w t) = cross w (edge t) - cross t (cross w axis) := by
      ext <;> simp [edge,cross] <;> ring
    rw [h,z]
    simp [cross]
  have a (x y : V) : edge (x+y) = edge x + edge y := by
    ext <;> simp [edge,cross] <;> ring
  have b (t : ℝ) (x : V) : edge (t • x) = t • edge x := left_scale ..
  rw [turn,turn,a,a,b,b,e,e,e]

theorem invariant (p : Thin u) (q : Thin w) (a : Spatial.sq u = 1)
    (b : Spatial.sq w = 1) (t : 0 < 1+dot u w) (y : V) :
    price w (turn (vector u w) 1 y) = price u y := by
  have z : cross (vector u w) axis = 0 := axis_of_faces p q
  have l : dot axis (turn (vector u w) 1 y) = dot axis y := by
    have r := dot_turn (vector u w) 1 axis y
    rwa [Spatial.axis _ _ z] at r
  have k := dot_turn (vector u w) 1 (edge u) y
  rw [comm z,normal a b t] at k
  rw [price,price,l,k]

end Chain
end Finish
end
end Bloom.Plan.MeshCert
