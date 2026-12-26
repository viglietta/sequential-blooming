import Blooming.PanelWeight
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
noncomputable section
variable {α : Type} {ℱ : Filter α} {b f g x y : α → ℝ} {u v : ℝ}
variable {F G P Q : α → V} {U W : V}

def twist (a d : V) (k l : ℝ) := (1 + dot a d)⁻¹ • (k • d - l • a)

def move (w z : V) := -(2/denom w 1) • z - (2/denom w 1) • cross w z

theorem shifted {n : ℕ} (d : Solid n) (i : Fin n) (p : V) :
    (d.hinge i).act 1 p = turn (d.hinge i).w 1 p +
      move (d.hinge i).w (twist (d.plane i.succ) (d.plane (d.tree.parent i))
        (d.offset i.succ) (d.offset (d.tree.parent i))) := by
  have t : cross (d.hinge i).w (d.hinge i).origin =
      twist (d.plane i.succ) (d.plane (d.tree.parent i))
        (d.offset i.succ) (d.offset (d.tree.parent i)) := by
    change cross (vector _ _) (d.pin i) = _
    rw [vector,left_scale,double_cross,d.child,d.parent]; rfl
  rw [←t,Hinge.act,←turn_diff,move]
  conv_lhs => arg 2; arg 2; unfold turn
  simp only [one_pow,mul_one]
  rw [neg_smul]
  abel

theorem offset_bound (h : Close ℱ b F G U) (z : Close ℱ b P Q W)
    (l : Near ℱ b f (fun _ => 0) 0) (r : Near ℱ b g (fun _ => 0) 0)
    (a : 1+dot U W ≠ 0) :
    Close ℱ b (fun i => twist (F i) (P i) (f i) (g i)) (fun _ => 0) 0 := by
  have q := ((z.zero_smul l).sub (h.zero_smul r)).smul
    (((Near.const _ _ 1).add (h.dot z)).inv a)
  exact q.change (fun _ => rfl) (fun _ => by simp) (by simp)

theorem move_bound (h : Close ℱ b F G U) (z : Close ℱ b P (fun _ => 0) 0) :
    Close ℱ b (fun i => move (F i) (P i)) (fun _ => 0) 0 := by
  have t := (Near.const ℱ b 1).add ((Near.const ℱ b ((1:ℝ)^2)).mul (h.dot h))
  have m := (Near.const ℱ b 2).div t (denom_pos U 1).ne'
  have q := (z.smul m.neg).sub ((h.cross z).smul m)
  have k (p : V) : cross p 0 = 0 := by simp [cross]
  exact q.change (fun _ => rfl) (fun _ => by simp [k]) (by simp [k])

end
end Bloom.Plan.MeshCert.Accuracy
