import Blooming.PanelNear

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

def Loading (s : Fin (n+16) → Time) :=
  ∀ i, s (idx (.inl i)) = if Route.read i then time.finish else time.start

theorem fixed_on_load (a : Strip d) (hs : Loading s) {f : Fin (n+17)}
    (hp : ¬member f) (hz : f ≠ smallFace n) (x : V) : place d s f x = x := by
  refine (Plan.depends (s:=s) (d:=d) (v:=d.action.clock.rest (folded _)) (l:=d.tree.path f) ?_ x).trans (d.action.folded_place _ _)
  intro j hj
  rw [a.tree] at hj
  obtain ⟨g,e⟩ := Plan.fixedPath (fun v => hp (from_refined v)) j hj
  rw [e,hs]
  have m : Route.read g = false := by
    by_contra! h
    have label : g = .Q ∨ g = .guard ∨ g = .Z := by cases g <;> first | decide | contradiction
    have eq := number_face f
    generalize ev : face f = z at eq
    subst f
    rw [tree_path,e] at hj
    rcases z with _|w|i
    · simp [Pattern.route] at hj
    · have wq : w ≠ .Q := by rintro rfl; exact hp (.inl ⟨0,Nat.zero_le _,rfl⟩)
      have wg : w ≠ .guard := by rintro rfl;exact hp (.inr rfl)
      have wz : w ≠ .Z := by rintro rfl;exact hz rfl
      rw [Pattern.route,ite_eq_right wg] at hj
      rcases label with rfl|rfl|rfl <;> cases w <;>
        contradiction
    exact hp (.inl ⟨i.val+1,i.isLt,rfl⟩)
  rw [m]
  rfl

end
end Bloom.Spatial.Panel.Strip
