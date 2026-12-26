import Blooming.BranchFace
import Blooming.OpeningTwo

namespace Bloom.Spatial
noncomputable section

theorem chord_unit {a b x : V} (ha : sq a = 1) (hb : sq b = 1) (hx : dot a x = 0)
    (adj : 0 < 1 + dot a b) :
    turn (vector a b) 1 x = x + (-dot b x / (1+dot a b)) • (a+b) := by
  let k := -dot b x / (1+dot a b)
  let y := x + k • (a+b)
  have ay : dot a y = -dot b x := by
    change dot a a = 1 at ha
    rw [show y = x+k • (a+b) from rfl,dot_plus,dot_right,dot_plus,hx,ha,zero_add]
    exact div_mul_cancel₀ _ adj.ne'
  have by' : dot b y = 0 := by
    change dot b b = 1 at hb
    rw [show y = x+k • (a+b) from rfl,dot_plus,dot_right,dot_plus,hb,dot_swap b a,
      add_comm (dot a b) 1,show k * (1+dot a b) = -dot b x from div_mul_cancel₀ _ adj.ne',
      add_neg_cancel]
  apply unique (cayley ..)
  change y - x = (1:ℝ) • cross (vector a b) (y+x)
  rw [one_smul,vector,left_scale,double_cross,dot_plus a y x,dot_plus b y x,ay,by',hx,add_zero,zero_add]
  have he : y - x = k • (a+b) := by unfold y; abel
  rw [he,show k = _ from (div_eq_inv_mul (-dot b x) (1+dot a b)),mul_smul]
  congr 1
  rw [smul_add,neg_smul,neg_smul]
  abel

namespace Solid
variable {n : Nat} {d : Solid n} {i : Fin n}
def lift (d : Solid n) (i : Fin n) (x : V) := (d.hinge i).act 1 x

theorem chord {x : V} (h : d.onFace i.succ x) :
    d.lift i x = x + ((d.offset (d.tree.parent i) - dot (d.plane (d.tree.parent i)) x) /
    (1 + dot (d.plane i.succ) (d.plane (d.tree.parent i)))) •
    (d.plane i.succ + d.plane (d.tree.parent i)) := by
  change d.pin i + turn (vector (d.plane i.succ) (d.plane (d.tree.parent i))) 1
    (x-d.pin i) = _
  rw [chord_unit (d.unit _) (d.unit _) (by rw [dot_minus,d.child,h.2,sub_self]) (d.adjacent i),
    dot_minus,d.parent,neg_sub,← add_assoc,add_sub_cancel]

theorem lift_out {x : V} (h : d.onFace i.succ x) :
    d.offset i.succ ≤ dot (d.plane i.succ) (d.lift i x) := by
  by_cases m : (d.hinge i).act 0 x = (d.hinge i).act 1 x
  · rw [lift,← m,Hinge.initial,h.2]
  exact (leaves_support h m one_pos).le

theorem dot_act {u : V} {k : ℝ} (axis : (d.hinge i).w = k • u) (x : V) (t : ℝ) :
    dot u ((d.hinge i).act t x) = dot u x := by
  rw [Hinge.act,dot_plus,axis,turn_scale,axis_component,dot_minus]
  ring

end Solid
end
end Bloom.Spatial
