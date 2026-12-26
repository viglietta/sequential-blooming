import Blooming.OnePause
import Blooming.Route

namespace Bloom.Plan
open Spatial
open Spatial.Solid (Setting Piece)
noncomputable section
variable {n : Nat} {j i : Fin n} {u : Time} {d : Solid n}

inductive Runs (d : Solid n) (j : Fin n) (u : Time) :
    Setting n → Setting n → List (Fin n) → Prop
  | done (s) : Runs d j u s s []
  | step {s t v i l} (a : d.Subturn s t i) (b : Piece j u s t i)
      (tail : Runs d j u t v l) : Runs d j u s v (i::l)

theorem Runs.append {a b c : Setting n} {l r}
    (p : Runs d j u a b l) (q : Runs d j u b c r) : Runs d j u a c (l ++ r) := by
  induction p with
  | done => exact q
  | step e h _ ih => exact .step e h (ih q)

theorem Runs.paused {a b : Setting n} {l} (p : Runs d j u a b l) :
    d.Paused j u a b l.length := by
  induction p with
  | done => exact .done _
  | step e h _ ih => exact .move e h ih

def increase (d : Solid n) (s : Setting n) (i : Fin n) (l r : Time) :=
  ∀ x y : Time, l.val ≤ x.val → x.val ≤ y.val → y.val ≤ r.val →
    ∀ p q, d.motion.Touch (Solid.put s i y) p q → d.motion.Touch (Solid.put s i x) p q

theorem segment {a b : Setting n} (h : increase d a i (a i) (b i))
    (lo : (a i).val < (b i).val) (same : ∀ z, z ≠ i → a z = b z) : d.Subturn a b i := by
  refine ⟨⟨fun e => lo.ne (congrArg Subtype.val e),same⟩,?_⟩
  intro x y ord
  rcases ord with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact h x y a b c
  exact (lo.not_ge (a.trans (b.trans c))).elim

theorem strict_increase {x : Pose n} (op : x i = false) (s : d.motion.Strict x i)
    {v w : Time} : increase d (time.rest x) i v w := by
  have put (z : Time) : Solid.put (time.rest x) i z = time.sweep x i z := by
    funext k
    simp [Solid.put,Clock.sweep,op]
  intro a b _ le _
  rw [put,put]
  exact s a b le

theorem full {x : Pose n} (ne : i ≠ j) (op : x i = false) (s : d.motion.Strict x i) :
    Runs d j u (time.rest x) (time.rest (toggle x i)) [i] := by
  refine .step (segment (strict_increase op s) ?_ ?_) ?_ (.done _)
  · simp [Clock.rest,toggle,op,time]
  · intro k hk; simp [Clock.rest,toggle,hk]
  · simp [Piece,ne,Clock.rest,toggle,op]

theorem begin_pause {x : Pose n} (op : x j = false) (s : d.motion.Strict x j)
    (pos : 0 < u.val) :
    Runs d j u (time.rest x) (Solid.put (time.rest x) j u) [j] := by
  refine .step (segment (strict_increase op s) ?_ ?_) ?_ (.done _)
  · simpa [Clock.rest,op,time,Solid.put] using pos
  · intro k hk; simp [Solid.put,hk]
  · simp [Piece,Clock.rest,op,Solid.put]

theorem resume {x : Pose n} (op : x j = false) (lt : u.val < 1)
    (s : increase d (time.rest x) j u time.finish) :
    Runs d j u (Solid.put (time.rest x) j u) (time.rest (toggle x j)) [j] := by
  have put (v : Time) : Solid.put (Solid.put (time.rest x) j u) j v =
      Solid.put (time.rest x) j v := by
    funext k
    by_cases e : k = j <;> simp [Solid.put,e]
  refine .step (segment ?_ ?_ ?_) ?_ (.done _)
  · simpa only [increase,put,Solid.put,ite_true,Clock.rest,toggle,op,Bool.not_false] using s
  · simpa [Clock.rest,toggle,op,time,Solid.put] using lt
  · intro k hk; simp [Solid.put,Clock.rest,toggle,hk]
  · simp [Piece,Clock.rest,toggle,op,Solid.put]

end
end Bloom.Plan
