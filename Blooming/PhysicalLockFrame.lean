import Blooming.PhysicalLockBudget

namespace Bloom.PhysicalLock
noncomputable section
open Spatial
variable {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}

structure Frame (d : Solid n) (x : Pose n) (i : Fin n) where
  a : Fin (n+1)
  b : Fin (n+1)
  probe : V
  gain : ℝ
  away : i ∉ d.tree.path a
  suffix : List (Fin n)
  after : i ∉ suffix
  path : d.tree.path b = d.tree.path (d.tree.parent i) ++ i :: suffix

namespace Frame
variable (f : Frame d x i)

def R := d.action.place (time.rest x) f.suffix
def N := f.R (d.plane f.b)-f.R 0
def p := d.relative (time.rest x) f.a (d.tree.parent i) f.probe
def opening (x : Pose n) (i : Fin n) (w : Time) := (time.sweep x i w i).val
def gap (w : Time) := f.gain * d.signed (time.sweep x i w) f.a f.b f.probe

theorem path_dot (p q : V) : dot f.N (f.R p - f.R q) = dot (d.plane f.b) (p-q) := by
  unfold N R
  induction f.suffix with
  | nil => simp [Action.place]
  | cons j l ih =>
    let g := (d.hinge j).act (time.rest x j).val
    let P := d.action.place (time.rest x) l
    change dot (g (P (d.plane f.b))-g (P 0)) (g (P p)-g (P q)) = _
    simp only [g,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,dot_turn]
    exact ih

theorem moving (w : Time) (y : V) :
    d.world (time.sweep x i w) f.b y =
      d.world (time.rest x) (d.tree.parent i) ((d.hinge i).act (opening x i w) (f.R y)) := by
  rw [Solid.world,f.path]
  exact d.action.active x i _ _ (d.tree.prior _) f.after y w

theorem inverse (w : Time) :
    f.R (d.relative (time.sweep x i w) f.a f.b f.probe) =
      (d.hinge i).act (-(opening x i w)) f.p := by
  apply d.action.cancel i (time.sweep x i w i)
  apply (d.action.inject (time.rest x) (d.tree.path (d.tree.parent i)) _ _).mp
  change d.world _ _ ((d.hinge i).act (opening x i w) (f.R _)) =
    d.world _ _ ((d.hinge i).act (opening x i w) ((d.hinge i).act _ _))
  rw [←f.moving, Solid.common,Hinge.undo,p,Solid.common]
  exact d.action.still x i f.away f.probe w

theorem gap_formula (w : Time) :
    f.gap w = f.gain * (dot f.N ((d.hinge i).act (-(opening x i w)) f.p - f.R 0)
      - d.offset f.b) := by
  rw [←f.inverse,f.path_dot,sub_zero]
  rfl

end Frame
end
end Bloom.PhysicalLock
