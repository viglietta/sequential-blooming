import Blooming.Seams

namespace Bloom.Spatial.Solid
noncomputable section
variable {n : Nat} {d : Solid n} {p q : d.Point}

abbrev Setting (n : Nat) := Fin n → Time

def SingleChange (s t : Setting n) (i : Fin n) :=
  s i ≠ t i ∧ ∀ j, j ≠ i → s j = t j

def Survives (d : Solid n) (p q : d.Point) :=
  (∃ s, d.motion.Touch s p q) ∧
  ∀ i, ∃ s t, SingleChange s t i ∧ d.motion.Touch s p q ∧ d.motion.Touch t p q

theorem Survives.swap (h : d.Survives p q) : d.Survives q p := by
  obtain ⟨⟨s,k⟩,u⟩ := h
  refine ⟨⟨s,Eq.symm k⟩,fun i => ?_⟩
  obtain ⟨t,v,r,a,b⟩ := u i
  exact ⟨t,v,r,Eq.symm a,Eq.symm b⟩

theorem Survives.lift {r : d.Point} (h : d.Survives p q) (j : d.Shared p r) : d.Survives r q := by
  have f (s : Setting n) (v : d.motion.Touch s p q) :
      d.motion.Touch s r q := (d.shared_place _ _ _ j).symm.trans v
  obtain ⟨⟨s,k⟩,u⟩ := h
  refine ⟨⟨s,f _ k⟩,fun i => ?_⟩
  obtain ⟨t,v,r,a,b⟩ := u i
  exact ⟨t,v,r,f t a,f _ b⟩

theorem skip_partial {i : Fin n} {s t : Setting n} (u : SingleChange s t i)
    {l : List (Fin n)} (e : i ∉ l) (x : V) :
    d.action.place t l x = d.action.place s l x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at e
    change d.action.act j (t j) (d.action.place t l x) =
      d.action.act j (s j) (d.action.place s l x)
    rw [ih e.2,u.2 j (Ne.symm e.1)]

theorem peel_partial {i : Fin n} (f : p.face = i.succ) (away : i ∉ d.tree.path q.face)
    (h : d.Survives p q) : ∃ r : d.Point, r.face = d.tree.parent i ∧ d.Shared p r := by
  obtain ⟨s,t,u,h0,h1⟩ := h.2 i
  have hit (z : Setting n) (k : d.motion.Touch z p q) :
      d.action.place z (d.tree.path (d.tree.parent i)) (d.action.act i (z i) p.p) =
      d.action.place z (d.tree.path q.face) q.p := by
    change d.action.place _ (d.tree.path p.face) p.p = _ at k
    rw [f,d.tree.step,Action.append] at k
    exact k
  have a := hit s h0
  have b := hit t h1
  rw [skip_partial (d:=d) u (d.tree.prior i),skip_partial (d:=d) u away,← a,d.action.inject] at b
  have e : (d.hinge i).act 1 p.p = p.p := d.action.rigid i _ _ _ u.1 b.symm time.finish
  have y := d.lifts_plane i p.p (by rw [← f];exact p.mem.2)
  rw [e] at y
  exact ⟨⟨_,p.p,p.mem.1,y⟩,rfl,rfl,i,f,rfl⟩

theorem shorter_partial (h : d.Survives p q) (ne : p.face ≠ q.face) (l : d.level q ≤ d.level p) :
    ∃ r, d.Shared p r ∧ d.level r < d.level p := by
  cases e : p.face using Fin.cases with
  | zero =>
    unfold level at l
    rw [e,d.tree.root] at l
    cases a : q.face using Fin.cases with
    | zero => exact False.elim (ne (e.trans a.symm))
    | succ j => simp [a,d.tree.step] at l
  | succ i =>
    unfold level at l
    rw [e] at l
    obtain ⟨r,g,k⟩ := peel_partial e (fun v => ne (e.trans (depth (d:=d) l v).symm)) h
    exact ⟨r,k,by simp [level,e,g,d.tree.step]⟩

theorem permanent_partial (h : d.Survives p q) : d.Glued p q := by
  suffices ∀ k, d.level p + d.level q < k → d.Glued p q from this _ (Nat.lt_succ_self _)
  intro k
  induction k generalizing p q with
  | zero => omega
  | succ k ih =>
    intro bound
    by_cases eq : p.face = q.face
    · obtain ⟨s,t⟩ := h.1
      change d.action.place _ (d.tree.path p.face) p.p = d.action.place _ (d.tree.path q.face) q.p at t
      rw [eq,d.action.inject] at t
      have e : p = q := by cases p;cases q;congr
      rw [e];exact .stay _
    rcases le_total (d.level q) (d.level p) with le|le
    · obtain ⟨r,i,l⟩ := shorter_partial h eq le
      exact .step (.inr (.inl i)) (ih (h.lift i) (by omega))
    · obtain ⟨r,i,l⟩ := shorter_partial h.swap (Ne.symm eq) le
      exact Glued.symm (.step (.inr (.inl i)) (ih (h.swap.lift i) (by omega)))

theorem breaker_partial {s : Setting n} (hit : d.motion.Touch s p q) (e : ¬ d.Glued p q) :
    ∃ i, ∀ a b, SingleChange a b i → d.motion.Touch a p q → ¬ d.motion.Touch b p q := by
  by_contra! no
  exact e (permanent_partial ⟨⟨_,hit⟩,no⟩)

def EndStep (d : Solid n) (s t : Setting n) :=
  (∃ i, SingleChange s t i) ∧ ∀ p q, d.motion.Touch t p q → d.motion.Touch s p q

theorem followed {s z : Setting n} (path : Walk d.EndStep s z)
    (hit : d.motion.Touch z p q) (i : Fin n) :
    d.motion.Touch s p q ∧ (s i ≠ z i →
      ∃ a b, SingleChange a b i ∧ d.motion.Touch a p q ∧ d.motion.Touch b p q) := by
  induction path with
  | stay => exact ⟨hit,fun ne => False.elim (ne rfl)⟩
  | @step a b c edge _ ih =>
    obtain ⟨⟨j,h⟩,k⟩ := edge
    obtain ⟨u,v⟩ := ih hit
    have t := k p q u
    refine ⟨t,fun ne => ?_⟩
    by_cases eq : i = j
    · subst j;exact ⟨a,b,h,t,u⟩
    · exact v (fun w => ne ((h.2 i eq).trans w))

theorem net_of_endsteps (path : Walk d.EndStep (time.rest (folded n)) (time.rest (flat n))) :
    d.Net := by
  apply d.net_iff.mpr
  intro p q hit
  apply permanent_partial
  exact ⟨⟨_,hit⟩,fun i => (followed path hit i).2
    (by intro h; have eq := congrArg Subtype.val h; exact zero_ne_one (α:=ℝ) eq)⟩

end
end Bloom.Spatial.Solid
