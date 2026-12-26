import Blooming.PlanShape

namespace Bloom.Pattern
variable {n : Nat}

private def cornerWeight : Face n → Nat
  | none => 0
  | some (.inl f) => (flagId f).val+1
  | some (.inr _) => 17

private def fixedMask (x : Triple n) :=
  (((corners x).map cornerWeight).sum, ((corners x).map (fun f => (cornerWeight f)^2)).sum)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
private theorem masks_unique (k : Nat) : ((fixed (k+1)).map fixedMask).Nodup := by
  exact of_decide_eq_true rfl

private theorem fixed_no_moving (pos : 0 < n) {x : Triple n} (hx : x ∈ fixed n)
    (i : Fin n) : (.inr i : Hinge n) ∉ incident x := by
  cases n with
  | zero => contradiction
  | succ k =>
    have test : (fixedInc (k+1)).all (fun l => l.all Sum.isLeft) = true := by rfl
    rw [← fixed_check] at test
    have eq := List.all_eq_true.mp test (incident x) (List.mem_map_of_mem hx)
    intro m
    have bad : false = true := List.all_eq_true.mp eq _ m
    contradiction

private theorem strip_moving (s : Bool) (i j : Fin n) :
    (.inr j : Hinge n) ∈ incident (strip s i) ↔ j = i := by
  cases s
  · change _ ∈ incident (rowC i) ↔ _
    simp [incident_C]
  · change _ ∈ incident (rowW i) ↔ _
    rw [incident_W]
    split <;> simp

private theorem decompose {x : Triple n} (hx : x ∈ vertices n) :
    x ∈ fixed n ∨ ∃ s i, x = strip s i := by
  simp only [vertices,List.mem_append,List.mem_map] at hx
  rcases hx with (h|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · exact .inl h
  · exact .inr ⟨false,i,rfl⟩
  · exact .inr ⟨true,i,rfl⟩

theorem corner_distinct {n : Nat} (pos : 0 < n) {x y : Triple n}
    (hx : x ∈ vertices n) (hy : y ∈ vertices n)
    (e : ∀ f, f ∈ corners x ↔ f ∈ corners y) : x = y := by
  have moving (i : Fin n) : (.inr i : Hinge n) ∈ incident x ↔ .inr i ∈ incident y := by
    rw [incident_iff,incident_iff,e,e]
  rcases decompose hx with a|⟨s,i,rfl⟩ <;> rcases decompose hy with b|⟨t,j,rfl⟩
  · have perm : (corners x).Perm (corners y) := by
      apply List.perm_of_nodup_nodup_toFinset_eq (simple hx pos) (simple hy pos)
      ext f
      simp only [List.mem_toFinset,e]
    have nd : ((fixed n).map fixedMask).Nodup := by
      cases n with
      | zero => contradiction
      | succ k => exact masks_unique k
    exact List.inj_on_of_nodup_map nd a b
      (Prod.ext (perm.map cornerWeight).sum_eq (perm.map (fun f => (cornerWeight f)^2)).sum_eq)
  · exact False.elim (fixed_no_moving pos a j ((moving j).mpr ((strip_moving t j j).mpr rfl)))
  · exact False.elim (fixed_no_moving pos b i ((moving i).mp ((strip_moving s i i).mpr rfl)))
  · have ij := (strip_moving t j i).mp ((moving i).mp ((strip_moving s i i).mpr rfl))
    have q := (e (side s)).mp List.mem_cons_self
    change side s ∈ [side t,F j.val (Nat.le_of_lt j.isLt),F (j.val+1) j.isLt] at q
    have st : s = t := by
      simpa only [List.mem_cons,List.not_mem_nil,side_eq,side_ne,or_false] using q
    rw [ij,st]

end Bloom.Pattern
