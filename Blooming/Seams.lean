import Blooming.Solid

namespace Bloom.Spatial.Solid
noncomputable section
variable {n : Nat} {d : Solid n} {p q : d.Point}

def Paired (d : Solid n) (p q : d.Point) (i : Fin n) :=
  ∃ s, d.motion.Touch (time.rest s) p q ∧ d.motion.Touch (time.rest (toggle s i)) p q

def Stable (d : Solid n) (p q : d.Point) :=
  (∃ s, d.motion.Touch (time.rest s) p q) ∧ ∀ i, d.Paired p q i

theorem Stable.swap (h : d.Stable p q) : d.Stable q p := by
  obtain ⟨⟨s,k⟩,u⟩ := h
  refine ⟨⟨s,Eq.symm k⟩,fun i => ?_⟩
  obtain ⟨t,a,b⟩ := u i
  exact ⟨t,Eq.symm a,Eq.symm b⟩

theorem Stable.lift {r : d.Point} (h : d.Stable p q) (j : d.Shared p r) : d.Stable r q := by
  have f (s : Pose n) (v : d.motion.Touch (time.rest s) p q) :
      d.motion.Touch (time.rest s) r q := (d.shared_place _ _ _ j).symm.trans v
  obtain ⟨⟨s,k⟩,u⟩ := h
  refine ⟨⟨s,f _ k⟩,fun i => ?_⟩
  obtain ⟨t,a,b⟩ := u i
  exact ⟨t,f t a,f _ b⟩

theorem skip {i : Fin n} {l : List (Fin n)} (e : i ∉ l) (s : Pose n) (x : V) :
    d.action.place (time.rest (toggle s i)) l x = d.action.place (time.rest s) l x := by
  have h := d.action.still s i e x time.finish
  unfold Action.during at h
  rw [show d.action.clock = time from rfl,Clock.endpoint] at h
  exact h

theorem peel {i : Fin n} (f : p.face = i.succ) (away : i ∉ d.tree.path q.face)
    (h : d.Paired p q i) : ∃ r : d.Point, r.face = d.tree.parent i ∧ d.Shared p r := by
  obtain ⟨s,h0,h1⟩ := h
  have hit (z : Pose n) (u : d.motion.Touch (time.rest z) p q) :
      d.action.place (time.rest z) (d.tree.path (d.tree.parent i))
        ((d.hinge i).act (time.rest z i).val p.p) =
      d.action.place (time.rest z) (d.tree.path q.face) q.p := by
    change d.action.place _ (d.tree.path p.face) p.p = _ at u
    rw [f,d.tree.step,Action.append] at u
    exact u
  have a := hit s h0
  have b := hit _ h1
  rw [skip (d:=d) (d.tree.prior i),skip (d:=d) away,← a,d.action.inject] at b
  have e : (d.hinge i).act 1 p.p = p.p := by
    cases r : s i
    · simpa [Clock.rest,toggle,r,time] using b
    · simpa [Clock.rest,toggle,r,time] using b.symm
  have y := d.lifts_plane i p.p (by rw [← f];exact p.mem.2)
  rw [e] at y
  exact ⟨⟨_,p.p,p.mem.1,y⟩,rfl,rfl,i,f,rfl⟩

theorem depth {i : Fin n} {f : Fin (n+1)}
    (u : (d.tree.path f).length ≤ (d.tree.path i.succ).length)
    (e : i ∈ d.tree.path f) : f = i.succ := by
  obtain ⟨t,_,k⟩ := d.tree.split e
  rw [k,d.tree.step] at u
  simp only [List.length_append,List.length_cons,List.length_nil] at u
  have a : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [a] at k
  cases f using Fin.cases with
  | zero => simp [d.tree.root] at k
  | succ j =>
    rw [d.tree.step] at k
    have q := congrArg List.getLast? k
    simpa using q

theorem back {R : d.Point → d.Point → Prop} (symm : ∀ x y, R x y → R y x)
    (w : Walk R p q) : Walk R q p := by
  suffices ∀ z, Walk R p z → Walk R q z from this p (.stay _)
  induction w with
  | stay => exact fun _ e => e
  | step e _ ih => exact fun _ k => ih _ (.step (symm _ _ e) k)

theorem Glued.symm (g : d.Glued p q) : d.Glued q p :=
  back (fun _ _ e => e.imp Eq.symm Or.symm) g

def level (d : Solid n) (p : d.Point) := (d.tree.path p.face).length

theorem shorter (h : d.Stable p q) (ne : p.face ≠ q.face) (l : d.level q ≤ d.level p) :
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
    obtain ⟨r,g,k⟩ := peel e (fun v => ne (e.trans (depth (d:=d) l v).symm)) (h.2 i)
    exact ⟨r,k,by simp [level,e,g,d.tree.step]⟩

theorem permanent (h : d.Stable p q) : d.Glued p q := by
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
    · obtain ⟨r,i,l⟩ := shorter h eq le
      exact .step (.inr (.inl i)) (ih (h.lift i) (by omega))
    · obtain ⟨r,i,l⟩ := shorter h.swap (Ne.symm eq) le
      exact Glued.symm (.step (.inr (.inl i)) (ih (h.swap.lift i) (by omega)))

theorem permanent_iff : d.Glued p q ↔ d.Stable p q := by
  refine ⟨fun g => ?_,permanent⟩
  exact ⟨⟨folded n,d.place_glued _ _ _ g⟩,fun i =>
    ⟨folded n,d.place_glued _ _ _ g,d.place_glued _ _ _ g⟩⟩

theorem breaker {s : Pose n} (h : d.motion.Touch (time.rest s) p q) (e : ¬ d.Glued p q) :
    ∃ i, ∀ t, d.motion.Touch (time.rest t) p q →
      ¬ d.motion.Touch (time.rest (toggle t i)) p q := by
  by_contra! no
  exact e (permanent ⟨⟨_,h⟩,no⟩)

theorem net_test : d.Net ↔ ∀ p q, d.motion.Touch (time.rest (flat n)) p q →
    ∀ i, d.Paired p q i := by
  rw [d.net_iff]
  exact ⟨fun k p q h => (permanent_iff.mp (k p q h)).2,
    fun k p q h => permanent ⟨⟨_,h⟩,k p q h⟩⟩

theorem survived {s z : Pose n} (path : Walk (Motion.Arc d.motion.Strict) s z)
    (hit : d.motion.Touch (time.rest z) p q) (i : Fin n) :
    d.motion.Touch (time.rest s) p q ∧ (s i ≠ z i → d.Paired p q i) := by
  induction path with
  | stay => exact ⟨hit,fun ne => False.elim (ne rfl)⟩
  | @step a b c edge _ ih =>
    obtain ⟨j,rfl,legal⟩ := edge
    obtain ⟨u,v⟩ := ih hit
    have k := legal _ _ (time.first time.finish) p q
    simp only [show d.motion.clock = time from rfl,Clock.initial,Clock.endpoint] at k
    have t := k u
    refine ⟨t,fun ne => ?_⟩
    by_cases eq : i = j
    · subst j;exact ⟨a,t,u⟩
    · exact v (by simpa [toggle,eq] using ne)

theorem net_of_strict (path : Motion.Success d.motion.Strict) : d.Net :=
  net_test.mpr fun _ _ h i => (survived path h i).2 (by simp [folded,flat])

end
end Bloom.Spatial.Solid
