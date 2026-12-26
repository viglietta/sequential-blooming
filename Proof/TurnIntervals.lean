import MotionResults

namespace Bloom.Results
open Spatial Spatial.Solid
open Search (Mode legal)
noncomputable section

variable {n : Nat} {d : Solid n} {m : Mode} {s t v : Setting n} {i : Fin n}
  {x : Pose n}

def ruleTurn (d : Solid n) (m : Mode) (s t : Setting n) (i : Fin n) : Prop :=
  match m with
  | .weak => s i ≠ t i ∧ clearTurn d s t i
  | .strict => d.Subturn s t i

inductive RuleMoves (d : Solid n) (m : Mode) :
    Setting n → Setting n → Option (Fin n) → Nat → Nat → Prop
  | done (s : Setting n) : RuleMoves d m s s none 0 0
  | step {s t v : Setting n} {i : Fin n} {next : Option (Fin n)} {l k : Nat}
      (turn : ruleTurn d m s t i) (tail : RuleMoves d m t v next l k) :
      RuleMoves d m s v (some i) (l+1) (k + interruption (t i) i next)

def sequentialUnder (d : Solid n) (m : Mode) (moves stops : Nat) : Prop :=
  ∃ first, RuleMoves d m (time.rest (folded n)) (time.rest (flat n)) first moves stops

namespace RuleMoves

theorem weak_iff {next l k} : RuleMoves d .weak s t next l k ↔ Moves d s t next l k := by
  constructor
  · intro path
    induction path with
    | done => exact .done _
    | step e _ ih => exact .step e.1 e.2 ih
  · intro path
    induction path with
    | done => exact .done _
    | step change clear _ ih => exact .step ⟨change,clear⟩ ih

theorem strict_iff {l} : (∃ next k, RuleMoves d .strict s t next l k) ↔ d.Segments s t l := by
  constructor
  · rintro ⟨_,_,path⟩
    induction path with
    | done => exact .done _
    | step e _ ih => exact .move e ih
  · intro path
    induction path with
    | done => exact ⟨_,_,.done _⟩
    | move e _ ih =>
      obtain ⟨_,_,tail⟩ := ih
      exact ⟨_,_,.step e tail⟩

private theorem put_start (s : Setting n) (i : Fin n) : put s i (s i) = s := by
  funext j
  by_cases e : j = i <;> simp [put,e]

private theorem put_same (h : ∀ j, j ≠ i → s j = t j) (u : Time) : put s i u = put t i u := by
  funext j
  by_cases e : j = i
  · simp [put,e]
  · simp [put,e,h j e]

private theorem last_between (a b : Time) : between a b b := by
  rcases le_total a.val b.val with h|h
  · exact .inl ⟨h,le_rfl⟩
  · exact .inr ⟨le_rfl,h⟩

def controlled (d : Solid n) (m : Mode) (s t : Setting n) (i : Fin n) : Prop :=
  (∀ j, j ≠ i → s j = t j) ∧
  ∀ u, between (s i) (t i) u →
    match m with
    | .weak => d.motion.Clear (put s i u)
    | .strict => ∀ p q, d.motion.Touch (put s i u) p q → d.motion.Touch s p q

theorem control (h : ruleTurn d m s t i) : controlled d m s t i := by
  cases m with
  | weak => exact h.2
  | strict =>
    refine ⟨h.1.2,?_⟩
    intro u hu p q hit
    have ord : OrderedAlong (s i) (t i) (s i) u := by
      rcases hu with a|a
      · exact .inl ⟨le_rfl,a⟩
      · exact .inr ⟨a.1,a.2,le_rfl⟩
    simpa only [put_start] using h.2 _ _ ord _ _ hit

theorem forget {next l k} (h : RuleMoves d m s t next l k) (safe : d.motion.Clear s) :
    Moves d s t next l k := by
  cases m with
  | weak => exact weak_iff.mp h
  | strict =>
    induction h with
    | done => exact .done _
    | @step a b c i j l k e _ ih =>
      have z := control e
      have ok : clearTurn d a b i :=
        ⟨z.1,fun u hu p q inner hit => safe p q inner (z.2 u hu p q hit)⟩
      have hb := ok.2 _ (last_between _ _)
      rw [put_same ok.1,put_start] at hb
      exact .step e.1.1 ok (ih hb)

theorem controlled.join (a : controlled d m s t i) (b : controlled d m t v i) :
    controlled d m s v i := by
  refine ⟨fun j ne => (a.1 j ne).trans (b.1 j ne),?_⟩
  intro u hu
  have split : between (s i) (t i) u ∨ between (t i) (v i) u := by
    rcases hu with h|h <;> rcases le_total u.val (t i).val with k|k
    · exact .inl (.inl ⟨h.1,k⟩)
    · exact .inr (.inl ⟨k,h.2⟩)
    · exact .inr (.inr ⟨h.1,k⟩)
    · exact .inl (.inr ⟨k,h.2⟩)
  rcases split with left|right
  · exact a.2 _ left
  rw [put_same a.1]
  cases m with
  | weak => exact b.2 _ right
  | strict =>
    have atT := a.2 _ (last_between _ _)
    rw [put_same a.1,put_start] at atT
    exact fun p q hit => atT p q (b.2 _ right p q hit)

private theorem whole (h : controlled d m (time.rest x) (time.rest (toggle x i)) i) :
    legal d m x i := by
  have inside (u : Time) :
      between (time.rest x i) (time.rest (toggle x i) i) (if x i then time.rev u else u) := by
    cases e : x i
    · simp only [Clock.rest,toggle,e,↓reduceIte,Bool.not_false]
      exact .inl u.property
    · simp only [Clock.rest,toggle,e,↓reduceIte,Bool.not_true]
      exact .inr (time.rev u).property
  cases m with
  | weak => exact fun u => h.2 _ (inside u)
  | strict =>
    by_contra bad
    obtain ⟨u,p,q,absent,hit⟩ := (d.strict_witness x i).mp bad
    exact absent (h.2 _ (inside u) p q hit)

theorem controlled.endpoint (h : controlled d m (time.rest x) t i)
    (ends : t i = time.start ∨ t i = time.finish) :
    time.rest x = t ∨ (time.rest (toggle x i) = t ∧ legal d m x i) := by
  by_cases eq : time.rest x i = t i
  · left
    funext j
    by_cases e : j = i
    · exact e.symm ▸ eq
    · exact h.1 j e
  have target : time.rest (toggle x i) = t := by
    funext j
    by_cases e : j = i
    · subst j
      cases u : x i <;> rcases ends with v|v <;> simp [Clock.rest,toggle,u,v] at eq ⊢
    · simpa [Clock.rest,toggle,e] using h.1 j e
  exact .inr ⟨target,whole (target.symm ▸ h)⟩

private def parameter (x : Pose n) (i : Fin n) (u : Time) :=
  if x i then time.rev u else u

private theorem sweep_parameter (x : Pose n) (i : Fin n) (u : Time) :
    time.sweep x i (parameter x i u) = put (time.rest x) i u := by
  funext j
  cases e : x i <;> simp [parameter,Clock.sweep,put,e,time.inv]

private theorem parameter_order {a b : Time}
    (h : OrderedAlong (time.rest x i) (time.rest (toggle x i) i) a b) :
    time.le (parameter x i a) (parameter x i b) := by
  cases e : x i
  · simp only [Clock.rest,toggle,parameter,e,↓reduceIte,Bool.not_false] at h ⊢
    change OrderedAlong time.start time.finish a b at h
    rcases h with h|h
    · exact h.2.1
    · exact (h.2.2.trans zero_le_one).trans h.1
  · simp only [Clock.rest,toggle,parameter,e,↓reduceIte,Bool.not_true] at h ⊢
    apply time.anti
    rcases h with h|h
    · exact (h.2.2.trans zero_le_one).trans h.1
    · exact h.2.1

theorem of_legal (h : legal d m x i) :
    ruleTurn d m (time.rest x) (time.rest (toggle x i)) i := by
  have change : SingleChange (time.rest x) (time.rest (toggle x i)) i := by
    constructor
    · cases e : x i <;> simp [Clock.rest,toggle,e,start_ne_finish,start_ne_finish.symm]
    · intro j ne
      simp [Clock.rest,toggle,ne]
  cases m with
  | weak =>
    refine ⟨change.1,change.2,?_⟩
    intro u _
    rw [← sweep_parameter]
    exact h _
  | strict =>
    refine ⟨change,?_⟩
    intro a b ord
    have e := h _ _ (parameter_order ord)
    change ∀ p q, d.motion.Touch (time.sweep x i (parameter x i b)) p q →
      d.motion.Touch (time.sweep x i (parameter x i a)) p q at e
    rw [sweep_parameter,sweep_parameter] at e
    exact e

end RuleMoves
end
end Bloom.Results
