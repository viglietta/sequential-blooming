import Blooming.PanelWalls

namespace Bloom.Plan
open Spatial
noncomputable section
variable {n : Nat} {d : Solid n}

theorem same_contact (s : Fin n → Time) (i : Fin n) (v w : Time)
    (safe : CheckAt d s i w) (p q : d.Point) (hit : loc s i p w = loc s i q w) :
    loc s i p v = loc s i q v := by
  have side {x y : d.Point} (away : i ∉ d.tree.path y.face)
      (e : loc s i x w = loc s i y w) : loc s i x v = loc s i y v := by
    rw [stationary s i away] at e ⊢
    have off : ¬ Moves s i x := fun u => safe x y u away e
    have k := determined s i (show time.start ≠ time.finish from
      fun h => zero_ne_one (congrArg Subtype.val h)) (not_ne_iff.mp off)
    exact (k v w).trans e
  by_cases m : i ∈ d.tree.path p.face
  · by_cases k : i ∈ d.tree.path q.face
    · obtain ⟨a,f⟩ := inside s i m
      obtain ⟨b,g⟩ := inside s i k
      rw [f,g,d.action.inject] at hit
      rw [f,g,d.action.cancel i _ a b hit]
    exact side k hit
  exact (side m hit.symm).symm

theorem both {x : Pose n} {i : Fin n} (safe : ∀ t, CheckAt d (time.rest x) i t) :
    d.motion.Strict x i := by
  have e (t : Time) : time.sweep x i t =
      Solid.put (time.rest x) i (if x i then time.rev t else t) := by
    funext j
    simp [Clock.sweep,Solid.put]
  intro v w _ p q h
  change d.motion.Touch (time.sweep x i v) p q
  change d.motion.Touch (time.sweep x i w) p q at h
  rw [e] at h ⊢
  exact same_contact _ _ _ _ (safe _) _ _ h

end
end Bloom.Plan

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

def exterior (f : Fin (n+17)) :=
  ¬member f ∧ f ≠ middle n ∧ f ≠ wall n

def Far (d : Solid (n+16)) (s : Fin (n+16) → Time) :=
  ∀ p q : d.Point, member p.face → p.face ≠ base n → exterior q.face →
    ¬ d.motion.Touch s p q

variable {a}
theorem Clearance.atTime (b : a.Clearance) (i : Fin n) (op : s (launch n) = time.finish)
    (endop : s (gate n) = time.finish) {t : Time} (h : Far d (Solid.put s (hinge i) t)) :
    Plan.CheckAt d s (hinge i) t := by
  intro p q mov away
  have m := a.carries s i mov
  by_cases same : member q.face
  · exact a.safe s (fun e => Sum.inr_ne_inl (idx_eq.mp e)) endop m same mov away t
  have strict := a.moving_off_base s i mov
  rw [← Plan.stationary s _ away t]
  by_cases adj : q.face = middle n ∨ q.face = wall n
  · have free : launch n ≠ hinge i := by simp [launch,hinge]
    exact b.avoid _ m strict p.mem (by simp [Solid.put,free,op]) adj q.mem
  exact h p q m strict ⟨same,not_or.mp adj⟩

theorem Clearance.both (b : a.Clearance) (i : Fin n) {x : Pose (n+16)}
    (op : x (launch n) = true) (endop : x (gate n) = true)
    (h : ∀ t, Far d (Solid.put (time.rest x) (hinge i) t)) : d.motion.Strict x (hinge i) :=
  Plan.both fun t => b.atTime _ _ (by simp [Clock.rest,op])
    (by simp [Clock.rest,endop]) (h t)

end Strip
end
end Bloom.Spatial.Panel
