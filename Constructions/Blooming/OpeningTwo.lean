import Blooming.OpeningPlane
import Blooming.PlanShape

namespace Bloom.Spatial.Solid
open Plan
noncomputable section
variable {n : Nat} {d : Solid n} {i j : Fin n}

theorem terminal_of_leaf (h : Pattern.Leaf d.tree i.succ) : d.Terminal i :=
  of_no_children ((h.resolve_left fun a => Fin.succ_ne_zero _ a.1).2)

theorem last_fold (l : List (Fin n)) (x : V)
    (avoid : i ∉ l) : d.action.place (time.rest (toggle (folded n) i)) l x = x := by
  have e : time.rest (toggle (folded n) i) = put (time.rest (folded n)) i time.finish := by
    funext k
    by_cases p : k = i <;> simp [p,Clock.rest,toggle,folded,put]
  rw [e,outside _ _ avoid]
  exact d.action.folded_place _ _

theorem child_at {s : Setting n} (a : d.Point) (e : a.face = i.succ)
    (fold : ∀ x, d.action.place s (d.tree.path (d.tree.parent i)) x = x)
    (z : Time) : loc s i a z = (d.hinge i).act z.val a.p := by
  change d.action.place _ (d.tree.path a.face) a.p = _
  rw [e,d.tree.step,Action.append,outside _ _ (d.tree.prior _),fold]
  change d.action.act i (put s i z i) a.p = _
  rw [show put s i z i = z by simp [put]]
  rfl

theorem opened {a : d.Point} (e : a.face = i.succ) :
    d.offset i.succ ≤ dot (d.plane i.succ)
      (d.motion.place (time.rest (toggle (folded n) i)) a) := by
  have place : d.motion.place (time.rest (toggle (folded n) i)) a =
      (d.hinge i).act 1 a.p := by
    change d.action.place (time.rest (toggle (folded n) i)) (d.tree.path a.face) a.p = _
    rw [e,d.tree.step,Action.append,last_fold _ _ (d.tree.prior i)]
    have u : time.rest (toggle (folded n) i) i = time.finish := by
      simp [Clock.rest,toggle,folded]
    change d.action.act i (time.rest _ i) a.p = _
    rw [u];rfl
  rw [place]
  have g := a.mem
  rw [e] at g
  by_cases m : (d.hinge i).act 0 a.p = (d.hinge i).act 1 a.p
  · rw [← m,Hinge.initial,g.2]
  exact (leaves_support g m one_pos).le

theorem second_turn (hi : d.Terminal i) (hj : d.Terminal j) (ne : i ≠ j)
    (sep : ∀ x, d.onFace j.succ x → ∀ t : Time,
      dot (d.plane i.succ) ((d.hinge j).act t.val x) < d.offset i.succ) :
    d.motion.Strict (toggle (folded _) i) j := by
  apply full_increase (by simp [toggle,Ne.symm ne,folded])
  apply (split_time _ _).mpr
  intro y pos _ a b mov _ hit
  have belongs : j ∈ d.tree.path a.face := by
    by_contra h
    exact mov ((stationary _ _ h _).trans (stationary _ _ h _).symm)
  have face := hj _ belongs
  have orig := a.mem
  rw [face] at orig
  have away : i ∉ d.tree.path (d.tree.parent j) := by
    intro h
    have a' : i ∈ d.tree.path j.succ := by
      rw [d.tree.step]
      exact List.mem_append.mpr (Or.inl h)
    exact ne (Fin.succ_inj.mp (hi _ a').symm)
  have place := child_at (s:=time.rest (toggle (folded n) i)) a face
    (fun x => last_fold _ x away)
  rw [place] at hit
  by_cases k : i ∈ d.tree.path b.face
  · have low := opened (hi _ k) (a:=b)
    rw [← hit] at low
    exact (sep _ orig y).not_ge low
  have off : (d.hinge j).act 0 a.p ≠ (d.hinge j).act 1 a.p := by
    intro eq
    apply mov
    rw [place,place]
    exact eq
  have h := leaves_support orig off (t:=y.val) pos
  have still : d.motion.place (time.rest (toggle (folded n) i)) b = b.p :=
    last_fold _ _ k
  rw [hit,still] at h
  exact h.not_ge (b.mem.1 _)

end
end Bloom.Spatial.Solid
