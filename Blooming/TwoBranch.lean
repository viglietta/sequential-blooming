import Blooming.FlatChord
import Blooming.OpeningTwo

namespace Bloom.Spatial.Solid
open Plan
noncomputable section
variable {n : Nat} {d : Solid n} {z w q : Fin n}

def two (z w : Fin n) := toggle (toggle (folded n) z) w

def before (d : Solid n) (w : Fin n) (f : Fin (n+1)) (x : V) :=
  if f = w.succ then d.lift w x else x

theorem two_rest (l : List (Fin n)) (x : V) (zz : z ∉ l) (ww : w ∉ l) :
    d.action.place (time.rest (two z w)) l x = x := by
  have h : time.rest (two z w) = put (time.rest (toggle (folded n) z)) w
      (time.rest (two z w) w) := by
    funext i
    by_cases m : i = w <;> simp [m,two,Clock.rest,toggle,put]
  rw [h,outside _ _ ww,last_fold _ _ zz]

theorem avoiding (a : d.Terminal z) (b : z ≠ q) : z ∉ d.tree.path (d.tree.parent q) := by
  intro e
  apply b
  apply Fin.succ_inj.mp
  symm
  apply a
  rw [d.tree.step]
  exact List.mem_append.mpr (Or.inl e)

theorem two_place (hz : d.Terminal z) (hw : d.Terminal w) (ne : z ≠ w)
    (a : d.Point) :
    d.motion.place (time.rest (two z w)) a =
      if a.face = z.succ then d.lift z a.p else d.before w a.face a.p := by
  have leaf (j : Fin n) (e : a.face = j.succ)
      (u : two z w j = true) (h : z ∉ d.tree.path (d.tree.parent j))
      (k : w ∉ d.tree.path (d.tree.parent j)) :
      d.motion.place (time.rest (two z w)) a = d.lift j a.p := by
    change d.action.place _ (d.tree.path a.face) a.p = _
    rw [e,d.tree.step,Action.append,two_rest _ _ h k]
    change d.action.act j (time.rest (two z w) j) a.p = _
    rw [show time.rest (two z w) j = time.finish by simp [Clock.rest,u]]
    rfl
  split
  next e => exact leaf _ e (by simp [two,toggle,ne,folded]) (d.tree.prior _) (avoiding hw ne.symm)
  next e =>
    unfold before
    split
    next f => exact leaf _ f (by simp [two,toggle,ne.symm,folded]) (avoiding hz ne) (d.tree.prior _)
    next f => exact two_rest _ _ (fun m => e (hz _ m)) (fun m => f (hw _ m))

theorem two_branch (hz : d.Terminal z) (hw : d.Terminal w) (ne : z ≠ w)
    (zq : z ≠ q) (wq : w ≠ q)
    (away : q ∉ d.tree.path z.succ) (within : q ∈ d.tree.path w.succ)
    {u p : V} {k : ℝ} (axis : (d.hinge q).w = k • u)
    (separate : ∀ x, d.onFace z.succ x → 0 ≤ dot u (d.lift z x - p) → d.lift z x = x)
    (low : ∀ f, q ∈ d.tree.path f → ∀ x, d.onFace f x → 0 ≤ dot u (d.before w f x - p))
    (exit : ∀ f, q ∈ d.tree.path f → f ≠ q.succ → ∀ x, d.onFace f x →
      ∀ t : Time, 0 < t.val → d.offset f <
        dot (d.plane f) ((d.hinge q).act t.val (d.before w f x))) :
    d.motion.Strict (two z w) q := by
  have off : two z w q = false := by simp [two,toggle,zq.symm,wq.symm,folded]
  apply full_increase off
  apply (split_time _ _).mpr
  intro t pos _ a b mov still hit
  have belongs : q ∈ d.tree.path a.face := by
    by_contra h
    exact mov ((stationary _ _ h _).trans (stationary _ _ h _).symm)
  have az : a.face ≠ z.succ := fun e => away (e ▸ belongs)
  have placed (y : Time) : loc (time.rest (two z w)) q a y =
      (d.hinge q).act y.val (d.before w a.face a.p) := by
    obtain ⟨v,h⟩ := Plan.inside (time.rest (two z w)) q belongs
    have act (r : Time) : loc (time.rest (two z w)) q a r = (d.hinge q).act r.val v := by
      rw [h,two_rest _ _ (avoiding hz zq) (avoiding hw wq)]
      rfl
    have start := act time.start
    unfold loc at start
    rw [show put (time.rest (two z w)) q time.start = time.rest (two z w) by
      funext i
      by_cases hi : i = q <;> simp [put,hi,Clock.rest,off],
      two_place hz hw ne,ite_eq_right az,show time.start.val = 0 from rfl,Hinge.initial] at start
    rw [act,start]
  rw [placed,two_place hz hw ne] at hit
  have original : (d.hinge q).act t.val (d.before w a.face a.p) = b.p := by
    split at hit
    next e =>
      have h := low _ belongs _ a.mem
      have same := dot_act axis (d.before w a.face a.p) t.val
      rw [hit] at same
      rw [dot_minus,← same,← dot_minus] at h
      exact hit.trans (separate _ (e ▸ b.mem) h)
    next =>
      have bw : b.face ≠ w.succ := fun e => still (e.symm ▸ within)
      simpa only [before,ite_eq_right bw] using hit
  have out : d.offset a.face <
      dot (d.plane a.face) ((d.hinge q).act t.val (d.before w a.face a.p)) := by
    by_cases e : a.face = q.succ
    · have raw : d.before w a.face a.p = a.p := by simp [before,e,wq.symm]
      have diff : (d.hinge q).act 0 a.p ≠ (d.hinge q).act 1 a.p := by
        intro eq
        apply mov
        rw [placed,placed,raw]
        exact eq
      rw [raw,e]
      exact leaves_support (e ▸ a.mem) diff pos
    exact exit _ belongs e _ a.mem t pos
  rw [original] at out
  exact out.not_ge (b.mem.1 _)

end
end Bloom.Spatial.Solid
