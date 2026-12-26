import Blooming.PlanShape
import Blooming.PlanContact

namespace Bloom.Plan
open Spatial Pattern Route
open Logic (N Test State)
open Spatial.Solid (Setting)
noncomputable section
variable {n : Nat} {d : Solid n}
theorem depends {s v : Setting n} {l : List (Fin n)}
    (eq : ∀ i ∈ l, s i = v i) (p : V) :
    d.action.place s l p = d.action.place v l p := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change d.action.act j (s j) (d.action.place s l p) =
      d.action.act j (v j) (d.action.place v l p)
    rw [eq j List.mem_cons_self,ih (fun i h => eq i (List.mem_cons_of_mem _ h))]

def refined (j : Fin (n+17)) := face j = W ∨ ∃ k, face j = panel k

theorem fixedPath {v : Fin (n+17)} (h : ¬refined (n:=n) v)
    (j : Fin (n+16)) (p : j ∈ (tree n).path v) :
    ∃ f, j = idx (.inl f) := by
  change j ∈ (route (face v)).map idx at p
  rcases e : face v with _ | (r | i)
  · simp [e,route] at p
  · have ne : r ≠ .guard := by
      rintro rfl
      exact h (.inl e)
    rw [e,route,ite_eq_right ne] at p
    obtain ⟨k,a,rfl⟩ := List.mem_map.mp p
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp a
    exact ⟨g,rfl⟩
  exact (h (.inr ⟨i,e⟩)).elim

variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)
  {D : Solid (N t+16)} {u : Time}

theorem fixedLoc (sh : D.tree = tree (N t)) {p : D.Point}
    (away : ¬refined (n:=N t) p.face) (x y : State m A) (f : Trace.Settings)
    (k : Fin (N t+16)) (z : Time) :
    loc (frozen t u x f) k p z = loc (time.rest (Route.set t f y)) k p z := by
  apply depends
  intro j hj
  rw [sh] at hj
  obtain ⟨r,rfl⟩ := fixedPath away j hj
  change Solid.put _ k z (flag t r) = Solid.put _ k z (flag t r)
  simp [Solid.put,frozen,Clock.rest,Route.set]

def LocalAt (d : Solid (N t+16)) (s : Setting (N t+16)) (k : Fin (N t+16)) (z : Time) :=
  ∀ p q : d.Point, Moves s k p → k ∉ d.tree.path q.face →
    (refined (n:=N t) p.face ∨ refined (n:=N t) q.face) →
    loc s k p z ≠ d.motion.place s q

def SweepTests (d : Solid (N t+16)) (u : Time) (x : State m A)
    (f : Trace.Settings) : List Trace.Flag → Prop
  | [] => True
  | i::l => (∀ z : Time, 0 < z.val →
      LocalAt t d (frozen t u x f) (flag t i) z) ∧ SweepTests d u x (Trace.toggle f i) l

theorem inherit_turns (sh : D.tree = tree (N t)) {x y : State m A}
    {f : Trace.Settings} {l : List Trace.Flag} (op : fresh f l)
    (h : Turns t D.motion.Strict y f l) (localTests : SweepTests t D u x f l) :
    Across t D u x f l := by
  induction l generalizing f with
  | nil => trivial
  | cons i l ih =>
    refine ⟨(split_time _ _).mpr ?_,ih op.2 h.2 localTests.2⟩
    intro z lo hi p q moves away hit
    by_cases data : refined (n:=N t) p.face ∨ refined (n:=N t) q.face
    · exact localTests.1 z lo p q moves away data hit
    obtain ⟨a,b⟩ := not_or.mp data
    have opened : Route.set t f y (flag t i) = false := by
      simpa only [Route.set,write_flag] using op.1
    have full := strict_increase (v:=time.start) (w:=time.finish) opened h.1
    apply (split_time _ _).mp full z lo hi p q _ away
    · rw [← stationary _ _ away z,← fixedLoc t (u:=u) sh b x,← fixedLoc t sh a x]
      rw [stationary _ _ away z]
      exact hit
    · simpa only [Moves,fixedLoc t sh a x y] using moves

end
end Bloom.Plan
