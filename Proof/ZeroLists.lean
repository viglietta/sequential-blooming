import TurnIntervals

namespace Bloom.Results
open Spatial Spatial.Solid
open Search (Mode legal)
noncomputable section

variable {n : Nat} {d : Solid n} {m : Mode} {s t : Setting n} {i : Fin n}
  {x y : Pose n} {next : Option (Fin n)} {l k : Nat}

namespace RuleMoves

private def pending (d : Solid n) (m : Mode) (x : Pose n) (s : Setting n)
    (next : Option (Fin n)) : Prop :=
  time.rest x = s ∨ ∃ i, next = some i ∧ controlled d m (time.rest x) s i

private theorem compress (p : RuleMoves d m s t next l k) (zero : k = 0)
    (x y : Pose n) (start : pending d m x s next) (last : t = time.rest y) :
    ∃ r, r ≤ l ∧ Count (Motion.Arc (legal d m)) (fun _ _ => 1) x y r := by
  induction p generalizing x with
  | done =>
    have a : time.rest x = time.rest y := by
      rcases start with h|⟨_,h,_⟩
      · exact h.trans last
      · cases h
    have eq : x = y := by
      funext i
      have h := congrFun a i
      cases e : x i <;> cases f : y i <;>
        simp [Clock.rest,e,f,start_ne_finish,start_ne_finish.symm] at h ⊢
    subst x
    exact ⟨0,le_rfl,.stay _⟩
  | @step a b c i j l k turn _ ih =>
    have free : interruption (b i) i j = 0 := by omega
    have tail : k = 0 := by omega
    have block : controlled d m (time.rest x) b i := by
      rcases start with eq|⟨_,eq,incoming⟩
      · rw [eq]; exact control turn
      · cases eq; exact incoming.join (control turn)
    have skip (ready : pending d m x b j) :
        ∃ r, r ≤ l+1 ∧ Count (Motion.Arc (legal d m)) (fun _ _ => 1) x y r := by
      obtain ⟨r,le,h⟩ := ih tail x ready last
      exact ⟨r,Nat.le_succ_of_le le,h⟩
    by_cases same : j = some i
    · exact skip (.inr ⟨i,same,block⟩)
    have ends : b i = time.start ∨ b i = time.finish := by
      by_cases h : b i = time.start
      · exact .inl h
      · exact .inr (by simpa [interruption,same,h] using free)
    rcases block.endpoint ends with eq|⟨eq,legalTurn⟩
    · exact skip (.inl eq)
    obtain ⟨r,le,h⟩ := ih tail (toggle x i) (.inl eq) last
    exact ⟨1+r,by omega,.step ⟨i,rfl,legalTurn⟩ h⟩

theorem coalesce (p : RuleMoves d m (time.rest x) (time.rest y) next l 0) :
    ∃ r, r ≤ l ∧ Count (Motion.Arc (legal d m)) (fun _ _ => 1) x y r :=
  compress p rfl x y (.inl rfl) rfl

theorem expand (p : Count (Motion.Arc (legal d m)) (fun _ _ => 1) x y l) :
    ∃ next, RuleMoves d m (time.rest x) (time.rest y) next l 0 := by
  induction p with
  | stay => exact ⟨_,.done _⟩
  | @step a b c l e _ ih =>
    obtain ⟨i,rfl,h⟩ := e
    obtain ⟨j,q⟩ := ih
    have zero : interruption (time.rest (toggle a i) i) i j = 0 := by
      cases e : a i <;> simp [Clock.rest,toggle,e,interruption]
    have path := RuleMoves.step (of_legal h) q
    rw [zero,Nat.zero_add] at path
    exact ⟨_,by simpa only [Nat.add_comm] using path⟩

theorem budget (p : RuleMoves d m s t next l k) : finished t + k ≤ finished s + l := by
  induction p with
  | done => simp
  | @step a b c i j l k h _ ih =>
    have single : SingleChange a b i := by cases m; exact h.1; exact ⟨h.1,h.2.1⟩
    have change := ledger single
    have pay : bit (b i) + interruption (b i) i j ≤ 1 := by
      by_cases endpt : b i = time.finish
      · simp [bit,interruption,endpt]
      · simp only [bit,ite_eq_right endpt,interruption]; split <;> omega
    omega

end RuleMoves

theorem sequentialUnder_weak : sequentialUnder d .weak l k ↔ sequential d l k :=
  exists_congr fun _ => RuleMoves.weak_iff

theorem sequentialUnder_strict :
    (∃ k, sequentialUnder d .strict l k) ↔
    d.Segments (time.rest (folded n)) (time.rest (flat n)) l := by
  unfold sequentialUnder
  rw [exists_comm,RuleMoves.strict_iff]

theorem sequentialUnder.weak (p : sequentialUnder d m l k) : sequential d l k := by
  obtain ⟨j,h⟩ := p
  exact ⟨j,h.forget d.safe⟩

theorem sequentialUnder.bound (p : sequentialUnder d m l k) : n + k ≤ l := by
  obtain ⟨_,h⟩ := p
  simpa [finished,bit,Clock.rest,folded,flat,start_ne_finish] using h.budget

theorem sequentialUnder.coalesce (p : sequentialUnder d m l 0) :
    ∃ r, r ≤ l ∧ uninterrupted d m r := by
  obtain ⟨_,h⟩ := p
  exact h.coalesce

theorem uninterrupted.expand (p : uninterrupted d m l) : sequentialUnder d m l 0 :=
  RuleMoves.expand p

theorem zero_bounded_iff (d : Solid n) (m : Mode) (bound : Nat) :
    (∃ l, l ≤ bound ∧ sequentialUnder d m l 0) ↔
    (∃ l, l ≤ bound ∧ uninterrupted d m l) := by
  constructor
  · rintro ⟨l,le,h⟩
    obtain ⟨r,hr,q⟩ := h.coalesce
    exact ⟨r,hr.trans le,q⟩
  · rintro ⟨l,le,h⟩
    exact ⟨l,le,h.expand⟩

theorem zero_minimum_iff (d : Solid n) (m : Mode) (l : Nat) :
    (sequentialUnder d m l 0 ∧ ∀ r, sequentialUnder d m r 0 → l ≤ r) ↔
    (uninterrupted d m l ∧ ∀ r, uninterrupted d m r → l ≤ r) := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨r,hr,q⟩ := p.coalesce
    exact ⟨(le_antisymm hr (h r q.expand)) ▸ q,fun k w => h k w.expand⟩
  · rintro ⟨p,h⟩
    refine ⟨p.expand,?_⟩
    intro r w
    obtain ⟨k,hk,q⟩ := w.coalesce
    exact (h k q).trans hk

theorem zero_iff_full (d : Solid n) (m : Mode) :
    (∃ l, sequentialUnder d m l 0) ↔ (∃ l, uninterrupted d m l) := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨r,_,q⟩ := h.coalesce
    exact ⟨r,q⟩
  · rintro ⟨l,h⟩
    exact ⟨l,h.expand⟩

theorem zero_iff_success (d : Solid n) (m : Mode) :
    (∃ l, sequentialUnder d m l 0) ↔ Motion.Success (legal d m) := by
  rw [zero_iff_full]
  exact ⟨fun ⟨_,p⟩ => p.walk,fun w => Walk.count w (fun _ _ => 1)⟩

theorem zero_iff_wins (b : Target.Drawing n) (m : Mode) :
    (∃ l, sequentialUnder b.solid m l 0) ↔ Target.Wins b m :=
  zero_iff_success b.solid m

theorem zero_iff_physical (b : Target.Drawing n) (m : Mode) :
    (∃ l, sequentialUnder b.solid m l 0) ↔ Motion.Success (PhysicalAngles.allowed b.solid m) :=
  (zero_iff_wins b m).trans (PhysicalAngles.same_answer b m)

theorem original_zero_iff (d : Solid n) :
    (∃ l, sequential d l 0) ↔ (∃ l, uninterrupted d .weak l) := by
  simpa only [sequentialUnder_weak] using zero_iff_full d .weak

end
end Bloom.Results
