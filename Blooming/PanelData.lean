import Blooming.PanelUnion
import Blooming.OpeningPlane

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

theorem from_refined {v : Fin (n+17)} (h : Plan.refined v) : member v := by
  rcases h with e | ⟨k,e⟩
  · exact .inr ((number_face _).symm.trans (congrArg number e))
  · exact .inl ⟨k.val+1,k.isLt,(number_face _).symm.trans (congrArg number e)⟩

include a in
theorem carries {p : d.Point} (i : Fin n) (m : Plan.Moves s (hinge i) p) : member p.face := by
  apply from_refined
  by_contra h
  have own : hinge i ∈ d.tree.path p.face := by
    by_contra away
    exact m ((Plan.stationary s _ away _).trans (Plan.stationary s _ away _).symm)
  rw [a.tree] at own
  obtain ⟨j,e⟩ := Plan.fixedPath h _ own
  exact Sum.inr_ne_inl (idx_eq.mp e)

def Outside (d : Solid (n+16)) (s : Fin (n+16) → Time) (i : Fin n) (t : Time) :=
  ∀ p q : d.Point, member p.face → ¬member q.face → Plan.Moves s (hinge i) p →
    Plan.loc s (hinge i) p t ≠ d.motion.place s q

include a in
theorem travel (i : Fin n) (opened : s (gate n) = time.finish) {l r : Time}
    (h : ∀ t : Time, l.val < t.val → t.val ≤ r.val → Outside d s i t) :
    Plan.increase d s (hinge i) l r := by
  apply (Plan.split_time _ _).mpr
  intro t lo hi p q move away
  have m := a.carries s i move
  by_cases same : member q.face
  · exact a.safe s (fun e => Sum.inr_ne_inl (idx_eq.mp e)) opened m same move away t
  exact h _ lo hi p q m same move

include a in
theorem turn {x : Pose (n+16)} (i : Fin n) (opened : x (gate n) = true)
    (op : x (hinge i) = false)
    (h : ∀ t : Time, 0 < t.val → Outside d (time.rest x) i t) :
    d.motion.Strict x (hinge i) :=
  Solid.full_increase op (a.travel _ i (by simp [Clock.rest,opened]) (fun t lo _ => h t lo))

end Strip
end
end Bloom.Spatial.Panel
