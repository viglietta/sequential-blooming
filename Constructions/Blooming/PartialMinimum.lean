import Blooming.PartialCount

namespace Bloom.Spatial.Solid
noncomputable section
variable {n : Nat} {d : Solid n} {s t : Setting n}
variable {j : Fin n} {u : Time} {k : Nat}

inductive Segments (d : Solid n) : Setting n → Setting n → Nat → Prop
  | done (s : Setting n) : Segments d s s 0
  | move {s t v i k} (h : d.Subturn s t i) (tail : Segments d t v k) :
      Segments d s v (k+1)

theorem Paused.segments (h : d.Paused j u s t k) : d.Segments s t k := by
  induction h with
  | done => exact .done _
  | move e _ _ ih => exact .move e ih

def bit (t : Time) : Nat := if t = time.finish then 1 else 0
def finished (s : Setting n) := ∑ i : Fin n, bit (s i)

theorem ledger {i : Fin n} (change : SingleChange s t i) :
    finished t + bit (s i) = finished s + bit (t i) := by
  have point (l : Fin n) : bit (t l) + (if l = i then bit (s i) else 0) =
      bit (s l) + (if l = i then bit (t i) else 0) := by
    by_cases e : l = i
    · subst l; simp [add_comm]
    · simp [e,change.2 l e]
  have e := congrArg (fun f : Fin n → Nat => ∑ i, f i) (funext point)
  simpa [finished,Finset.sum_add_distrib] using e

theorem Segments.bound (h : d.Segments s t k) : finished t ≤ finished s + k := by
  induction h with
  | done => simp
  | @move a b c i l e _ ih =>
    have r := ledger e.1
    have le : bit (b i) ≤ 1 := by unfold bit; split <;> omega
    omega

inductive Straight (d : Solid n) : Pose n → Pose n → Nat → Prop
  | done (s : Pose n) : Straight d s s 0
  | move {s t i k} (opens : s i = false) (h : d.motion.Strict s i)
      (tail : Straight d (toggle s i) t k) : Straight d s t (k+1)

theorem Straight.walk {x y : Pose n} (h : d.Straight x y k) :
    Walk (Motion.Arc d.motion.Strict) x y := by
  induction h with
  | done => exact .stay _
  | move _ e _ ih => exact .step ⟨_,rfl,e⟩ ih

theorem full {x : Pose n} {i : Fin n} (h : d.Subturn (time.rest x) t i)
    (gain : finished t = finished (time.rest x) + 1) :
    t = time.rest (toggle x i) ∧ x i = false ∧ d.motion.Strict x i := by
  have r := ledger h.1
  have h0 : x i = false := by
    cases e : x i
    · rfl
    · have one : bit (time.rest x i) = 1 := by simp [bit,Clock.rest,e]
      have le : bit (t i) ≤ 1 := by unfold bit; split <;> omega
      omega
  have h1 : t i = time.finish := by
    by_contra no
    have zero : bit (t i) = 0 := by simp [bit,no]
    omega
  constructor
  · funext j
    by_cases hj : j = i
    · subst j; simp [Clock.rest,toggle,h0,h1]
    · rw [←h.1.2 j hj];simp [Clock.rest,toggle,hj]
  · refine ⟨h0,?_⟩
    intro a b le
    have ord : OrderedAlong (time.rest x i) (t i) a b := by
      rw [h1,show time.rest x i = time.start by simp [Clock.rest,h0]]
      exact .inl ⟨a.property.1,le,b.property.2⟩
    have eq (v : Time) : put (time.rest x) i v = time.sweep x i v := by
      funext j; simp [put,Clock.sweep,h0]
    have act := h.2 a b ord
    rw [eq,eq] at act
    exact act

theorem Segments.tight (h : d.Segments s t k) (e : finished t = finished s + k)
    (x y : Pose n) (hx : s = time.rest x) (hy : t = time.rest y) :
    d.Straight x y k := by
  induction h generalizing x with
  | done =>
    have eq : x = y := by
      funext i
      have w := congrFun (hx.symm.trans hy) i
      cases hx' : x i <;> cases hy' : y i <;>
        simp [Clock.rest,hx',hy',start_ne_finish,start_ne_finish.symm] at w ⊢
    subst x;exact .done _
  | @move a b c i l turn tail ih =>
    subst a
    have le := tail.bound
    have bnd := ledger turn.1
    have hl : bit (b i) ≤ 1 := by unfold bit; split <;> omega
    obtain ⟨eq,opens,ok⟩ := full turn (by omega)
    exact .move opens ok (ih (by omega) _ eq hy)

theorem cost (h : d.Segments (time.rest (folded n)) (time.rest (flat n)) k) :
    n ≤ k ∧ (k = n → d.Straight (folded n) (flat n) n) := by
  have a : finished (time.rest (folded n)) = 0 := by
    simp [finished,bit,Clock.rest,folded,start_ne_finish]
  have b : finished (time.rest (flat n)) = n := by simp [finished,bit,Clock.rest,flat]
  have le := h.bound
  refine ⟨by omega,?_⟩
  rintro rfl
  exact h.tight (by omega) _ _ rfl rfl

theorem optimal_pause (hu : 0 < u.val ∧ u.val < 1)
    (h : d.Paused j u (time.rest (folded n)) (time.rest (flat n)) k)
    (no : ¬ d.Straight (folded n) (flat n) n) :
    d.Net ∧ k = n+1 ∧ d.Segments (time.rest (folded n)) (time.rest (flat n)) k ∧
      ∀ l, d.Segments (time.rest (folded n)) (time.rest (flat n)) l → k ≤ l := by
  obtain ⟨net,eq⟩ := one_pause hu h
  refine ⟨net,eq,h.segments,fun l path => ?_⟩
  obtain ⟨le,f⟩ := cost path
  have ne := mt f no
  omega

end
end Bloom.Spatial.Solid
