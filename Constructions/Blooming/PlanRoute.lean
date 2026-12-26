import Blooming.PlanTurns

namespace Bloom.Plan
open Spatial Logic Pattern Route
noncomputable section
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)
    {d : Solid (N t+16)} {u : Time}
    (f : Word m) (i : A) (a : A → Bool)

def loaded := Logic.put false f f (Spare.keep i a)
def excess := Logic.put true f f (Spare.keep i a)
def target := Logic.put true f f a
def changes (s : Trace.Settings) (x y : State m A) :=
  diff (Route.set t s x) (Route.set t s y) (List.finRange _)

def order :=
  pre.map (flag t) ++ changes t Route.read (foldedBits t) (loaded f i a) ++
  [coord t .z] ++ arrive.map (flag t) ++ [coord t .z] ++ [coord t (.aux i)] ++
  depart.map (flag t) ++ changes t release (target f a) (flatBits t) ++ post.map (flag t)

def Six (d : Solid (N t+16)) (u : Time) :=
  Across t d u (loaded f i a) Route.read arrive ∧
  increase d (time.rest (Route.set t work (loaded f i a))) (coord t .z) u time.finish

theorem select_eq :
    Route.set t work (excess f i a) =
      toggle (Route.set t work (loaded f i a)) (coord t .z) := by
  funext k
  rcases cover t k with ⟨r,rfl⟩|⟨s,rfl⟩
  · simp [Route.set,toggle]
  cases s <;> simp [Route.set,toggle,loaded,excess,Logic.put,value,physical]

theorem clear_eq (off : a i = false) :
    Route.set t work (target f a) =
      toggle (Route.set t work (excess f i a)) (coord t (.aux i)) := by
  funext k
  rcases cover t k with ⟨r,rfl⟩|⟨s,rfl⟩
  · simp [Route.set,toggle]
  cases s <;> simp [Route.set,toggle,target,excess,Logic.put,value,physical,Spare.keep]
  split <;> simp_all

theorem load_phase (fw : Forward t d.motion.Strict) :
    Runs d (coord t .z) u (time.rest (folded _))
      (time.rest (Route.set t Route.read (loaded f i a)))
      (pre.map (flag t) ++ changes t Route.read (foldedBits t) (loaded f i a)) := by
  rw [← init t]
  apply (flags (u:=u) (by exact ⟨rfl,rfl,rfl,trivial⟩) fw.start).append
  apply fill fw.load
  · simp only [Route.set,view_write]; rfl
  · simp only [Route.set,view_write]
  · simp [Route.set,foldedBits,folded,loaded,value,physical,Logic.put]
  intro k hk
  rcases cover t k with ⟨r,rfl⟩|⟨s,rfl⟩
  · simp only [Route.set,write_flag] at hk ⊢; exact hk
  · simp [Route.set,foldedBits,folded] at hk

theorem end_phase (fw : Forward t d.motion.Strict) (p : Spare.Prepared t f i a) :
    Runs d (coord t .z) u (time.rest (Route.set t work (target f a)))
      (time.rest (flat _)) (depart.map (flag t) ++
      changes t release (target f a) (flatBits t) ++ post.map (flag t)) := by
  rw [← finish t,← done_all]
  apply Runs.append _ (flags (by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) fw.endgame)
  apply (flags (u:=u) (by exact ⟨rfl,rfl,trivial⟩) (fw.exit _ p.exit)).append
  apply fill fw.unload
  · simp only [Route.set,view_write]; rfl
  · simp only [Route.set,view_write]
  · simp [Route.set,flatBits,flat,value,physical,Logic.put]
  intro k hk
  rcases cover t k with ⟨r,rfl⟩|⟨s,rfl⟩
  · simp only [Route.set,write_flag] at hk ⊢; exact hk
  · simp [Route.set,flatBits,flat]

theorem pause_phase (fw : Forward t d.motion.Strict) (p : Spare.Prepared t f i a)
    (hu : 0 < u.val ∧ u.val < 1) (six : Six t f i a d u) :
    Runs d (coord t .z) u (time.rest (Route.set t Route.read (loaded f i a)))
      (time.rest (Route.set t work (target f a)))
      ([coord t .z] ++ arrive.map (flag t) ++ [coord t .z] ++ [coord t (.aux i)]) := by
  have op (g) : Route.set t g (loaded f i a) (coord t .z) = false := by
    simp [Route.set,loaded,value,physical,Logic.put]
  have h := fw.load _ (by simp only [Route.set,view_write]) .z (op Route.read)
  have one := begin_pause (op Route.read) h hu.1
  have two := across (by exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩) six.1
  have three := resume (op work) hu.2 six.2
  rw [← select_eq] at three
  apply ((one.append two).append three).append
  have step := fw.data (excess f i a) (.aux i) p.clear.1 (by
    rw [← clear_eq t f i a p.off,Route.set,view_write];exact p.clear.2.1)
  rw [clear_eq t f i a p.off]
  apply full (by simp) _ step
  simp [Route.set,excess,value,physical,Logic.put,Spare.keep]

theorem certificate (fw : Forward t d.motion.Strict) (p : Spare.Prepared t f i a)
    (hu : 0 < u.val ∧ u.val < 1) (six : Six t f i a d u) :
    Runs d (coord t .z) u (time.rest (folded _)) (time.rest (flat _)) (order t f i a) := by
  have h := ((load_phase t f i a fw).append (pause_phase t f i a fw p hu six)).append
    (end_phase t f i a fw p)
  simpa only [order,List.append_assoc] using h

end
end Bloom.Plan
