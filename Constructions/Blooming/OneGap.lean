import Blooming.Family

namespace Bloom.Spatial.Solid
noncomputable section
variable {n : Nat} {d : Solid n} {p q : d.Point} {s z : Pose n}

def SameSide (d : Solid n) (p q : d.Point) (i : Fin n) :=
  i ∈ d.tree.path p.face ↔ i ∈ d.tree.path q.face

theorem unchanged {i : Fin n} (e : d.SameSide p q i)
    (a : d.motion.Touch (time.rest s) p q) :
    d.motion.Touch (time.rest (toggle s i)) p q := by
  change d.action.place _ (d.tree.path p.face) p.p = d.action.place _ (d.tree.path q.face) q.p at a ⊢
  by_cases l : i ∈ d.tree.path p.face
  · obtain ⟨b,nb,x⟩ := d.tree.split l
    obtain ⟨c,nc,y⟩ := d.tree.split (e.mp l)
    rw [x,y,Action.append,Action.append,d.action.inject] at a ⊢
    have h : d.action.place (time.rest s) b p.p = d.action.place (time.rest s) c q.p :=
      d.action.cancel i _ _ _ a
    change d.action.act i _ (d.action.place _ b p.p) = d.action.act i _ (d.action.place _ c q.p)
    rw [skip (d:=d) nb,skip (d:=d) nc,h]
  · rw [skip (d:=d) l,skip (d:=d) (mt e.mpr l)]
    exact a

theorem vary (h : ∀ i, s i ≠ z i → d.SameSide p q i)
    (a : d.motion.Touch (time.rest s) p q) : d.motion.Touch (time.rest z) p q := by
  suffices ∀ l : List (Fin n), (∀ i, s i ≠ z i → i ∈ l) → d.motion.Touch (time.rest z) p q
    from this (List.finRange _) (by simp)
  intro l
  induction l generalizing s with
  | nil =>
    intro k
    have eq : s = z := funext (fun i => Classical.byContradiction fun ne => List.not_mem_nil (k i ne))
    exact eq ▸ a
  | cons j l ih =>
    intro k
    by_cases u : s j = z j
    · apply ih h a
      intro i ne
      exact (List.mem_cons.mp (k i ne)).resolve_left (by rintro rfl;contradiction)
    · have t : toggle s j j = z j := by
        cases x : s j <;> cases y : z j <;> simp_all [toggle]
      have f : ∀ i, toggle s j i ≠ z i → i ≠ j ∧ s i ≠ z i := by
        intro i ne
        have v : i ≠ j := by rintro rfl;contradiction
        exact ⟨v,by simpa [toggle,v] using ne⟩
      exact ih (fun i ne => h i (f i ne).2) (unchanged (h j u) a)
        (fun i ne => (List.mem_cons.mp (k i (f i ne).2)).resolve_left (f i ne).1)

theorem one_gap {i : Fin n} {s' : Pose n}
    (left : Walk (Motion.Arc d.motion.Strict) (folded n) s)
    (right : Walk (Motion.Arc d.motion.Strict) (toggle s i) (flat n))
    (aux : d.motion.Strict s' i)
    (test : ∀ p q, d.motion.Touch (time.rest (flat n)) p q → ¬d.SameSide p q i →
      (∃ j, s j ≠ s' j ∧ ¬d.SameSide p q j) → d.motion.Touch (time.rest s) p q) :
    d.Net := by
  have step : ∀ p q, d.motion.Touch (time.rest (flat n)) p q →
      d.motion.Touch (time.rest (toggle s i)) p q → d.motion.Touch (time.rest s) p q := by
    intro p q fin hit
    by_cases same : d.SameSide p q i
    · simpa using unchanged same hit
    by_cases u : ∃ j, s j ≠ s' j ∧ ¬d.SameSide p q j
    · exact test _ _ fin same u
    push Not at u
    have r : d.motion.Touch (time.rest (toggle s' i)) p q := by
      apply vary _ hit
      intro j ne
      apply u j
      intro e
      simp [toggle,e] at ne
    have w := aux _ _ (time.first time.finish) p q
    simp only [show d.motion.clock = time from rfl,Clock.initial,Clock.endpoint] at w
    exact vary (fun j ne => u j (Ne.symm ne)) (w r)
  apply net_test.mpr
  intro p q fin j
  obtain ⟨hit,b⟩ := survived right fin j
  have old := step _ _ fin hit
  by_cases eq : j = i
  · subst j;exact ⟨s,old,hit⟩
  cases e : s j
  · exact b (by simp [toggle,eq,e,flat])
  · exact (survived left old j).2 (by simp [folded,e])

end
end Bloom.Spatial.Solid

namespace Bloom.Route
open Spatial Logic Pattern
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)
def prefixTurns : List Trace.Flag := [.b,.d,.E,.B]
def ready := advance read prefixTurns
def beforeC := set t ready

omit [DecidableEq A] in
theorem witnesses {s f : Word m} {adj : Word m → Word m → Prop} (g : Graph t adj s f) :
    (∃ x, Entry t x) ∧ ∃ y, Exit t y := by
  obtain ⟨a,ea⟩ := g.witness g.source
  obtain ⟨d,ed⟩ := g.witness g.finish
  exact ⟨⟨put false s s a,(entry_iff g.bounds _).mpr
    ⟨rfl,imb_encode _,imb_encode _,ea,by simp [put,encode,g.startBit]⟩⟩,
    put true f f d,(exit_iff g.bounds _).mpr
    ⟨rfl,imb_encode _,imb_encode _,ed,by simp [put,encode,g.endBit]⟩⟩

def CrossCheck (d : Solid (N t+16)) (x y : State m A) :=
  ∀ p q, d.motion.Touch (time.rest (flat _)) p q → ¬d.SameSide p q (flag t .C) →
    (∃ j, value x j ≠ value y j ∧ ¬d.SameSide p q (coord t j)) →
    d.motion.Touch (time.rest (beforeC t y)) p q

theorem only_C {d : Solid (N t+16)} (h : Forward t d.motion.Strict)
    {x y : State m A} (en : Entry t x) (ex : Exit t y)
    (initial : Turns t d.motion.Strict y read prefixTurns)
    (pairs : CrossCheck t d x y) : d.Net := by
  have move : d.motion.Strict (beforeC t x) (flag t .C) :=
    (h.approach x en).2.2.2.2.1
  have left : Walk (Motion.Arc d.motion.Strict) (folded _) (beforeC t y) := by
    rw [← init t]
    apply (perform t h.start).concat
    apply Walk.concat _ (perform t initial)
    apply select t h.load
    · simp only [set,view_write];rfl
    · simp only [set,view_write]
    intro i hi
    rcases cover t i with ⟨f,rfl⟩|⟨a,rfl⟩
    · simp only [set,write_flag] at hi ⊢;exact hi
    · simp [set,foldedBits,folded] at hi
  have after : toggle (beforeC t y) (flag t .C) = set t work y := by
    rw [← write_view t (toggle _ _),step_flag]
    simp only [beforeC,set,view_write]
    rfl
  apply Solid.one_gap (i:=flag t .C) left (by
    rw [after]
    exact unload_exit t y (h.exit y ex) h.unload h.endgame) move
  rintro p q e sep ⟨j,ne,away⟩
  rcases cover t j with ⟨k,rfl⟩|⟨k,rfl⟩
  · simp [beforeC,set] at ne
  · exact pairs p q e sep ⟨k,fun v => ne (by simp [beforeC,set,v]),away⟩

end Bloom.Route
