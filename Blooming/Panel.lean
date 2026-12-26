import Blooming.Root
import Blooming.Obstruction
import Blooming.HingeFormula

namespace Bloom.Cert.Ref.Panel
open Tangent
open Bloom.Spatial (vec)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
abbrev R3 := Spatial.V
abbrev eval (x : Point) := Expr.eval realRoot x
def pt (x : Point) (p : Pt) := vec (Expr.point realRoot x p)
def relative (x : Point) (i : Nat) := pt x (node i) - pt x O
def U (x : Point) (f : Face) := pt x (unit (plane f).N)
def W (x : Point) (f : Face) := pt x (w f)
variable (x : Point)

theorem dot_eval (a b : Pt) :
    eval x (V.dot a b) = Spatial.dot (pt x a) (pt x b) := rfl
theorem cross_pt (a b : Pt) :
    pt x (V.cross a b) = Spatial.cross (pt x a) (pt x b) := rfl
theorem sub_pt (a b : Pt) : pt x (a-b) = pt x a - pt x b := rfl
theorem add_pt (a b : Pt) : pt x (a+b) = pt x a + pt x b := rfl
theorem scale_pt (t : X) (p : Pt) : pt x (V.scale t p) = eval x t • pt x p := rfl
theorem norm_eval (a : Pt) : eval x (norm a) = Spatial.mag (pt x a) := rfl
theorem unit_pt (a : Pt) : pt x (unit a) = Spatial.dir (pt x a) := by
  change (((1:Int):ℝ) / Spatial.mag (pt x a)) • pt x a = _
  rw [Int.cast_one];rfl
theorem w_pt (f : Face) :
    W x f = Spatial.vector (U x f) (U x (parent f)) := by
  change (((1:Int):ℝ) / (((1:Int):ℝ)+Spatial.dot (U x f) (U x (parent f)))) •
    Spatial.cross (U x f) (U x (parent f)) = _
  rw [Int.cast_one,one_div];rfl

theorem axis_pt {a : Pt} (v : Spatial.sq (pt x a) = 1) (t : X) (p : Pt) :
    pt x (axis a t p) = Spatial.turn (pt x a) (eval x t) (pt x p) := by
  change pt x p + (((2:Int):ℝ)*eval x t / (((1:Int):ℝ)+ eval x t*eval x t)) •
    Spatial.cross (pt x a) (pt x p + eval x t • Spatial.cross (pt x a) (pt x p)) = _
  rw [Int.cast_one,Int.cast_ofNat]
  exact Spatial.formula v _ _

theorem oldE : pt x (old 6)-pt x O = pt x E0 := by
  ext <;> norm_num [pt,vec,O,E0,old,Expr.point,eval,Expr.eval]

theorem oldD : relative x 4 = pt x D4 := by
  ext <;> norm_num [relative,pt,vec,node,O,D4,old,Expr.point,eval,Expr.eval] <;> ring

theorem rawC : pt x C.N = (1/(4230:ℝ)) • Spatial.cross (pt x d0) (pt x E0) := by
  let n := Spatial.cross (pt x (old 6)-pt x (old 3)) (pt x (old 5)-pt x (old 3))
  change (((1:Int):ℝ)/n.2.1) • n = _
  norm_num [n,Spatial.cross,pt,vec,Expr.point,Expr.eval,old,d0,E0]

theorem rawc : pt x c.N = Spatial.cross (pt x E0) (pt x D4) := by
  have eq (a b z : R3) : Spatial.cross (b-a) (z-a) = Spatial.cross (a-z) (b-z) := by
    ext <;> simp [Spatial.cross] <;> ring
  change Spatial.cross (pt x (old 4)-pt x (old 6)) (pt x O-pt x (old 6)) = _
  rw [eq,oldE,← oldD]
  rfl

theorem positiveE : 0 < Spatial.sq (pt x E0) := by
  norm_num [pt,vec,Spatial.dot,Spatial.sq,Expr.point,Expr.eval,E0]

theorem positiveF : 0 < Spatial.sq (pt x d0) := by
  norm_num [pt,vec,Spatial.dot,Spatial.sq,Expr.point,Expr.eval,d0]

theorem positiveC : 0 < Spatial.sq (pt x C.N) := by
  rw [rawC]
  norm_num [pt,vec,Spatial.dot,Spatial.sq,Spatial.cross,Expr.point,Expr.eval,d0,E0]

theorem unitF : Spatial.sq (pt x F) = 1 := by
  rw [F,unit_pt];exact Spatial.dir_unit (positiveF x)
theorem unitE : Spatial.sq (pt x edge) = 1 := by
  rw [edge,unit_pt];exact Spatial.dir_unit (positiveE x)
theorem unitC : Spatial.sq (U x .C) = 1 := by
  change Spatial.sq (pt x (unit C.N)) = 1
  rw [unit_pt];exact Spatial.dir_unit (positiveC x)

end
end Bloom.Cert.Ref.Panel
