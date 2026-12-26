import Blooming.Plan

namespace Bloom.Plan
open Spatial Logic Pattern Route
open Trace (Flag Settings)
noncomputable section
variable {m : Nat} {A : Type} [DecidableEq A] {t : Test m A}
  {d : Solid (N t + 16)} {j : Fin (N t+16)} {u : Time}

def fresh (f : Settings) : List Flag → Prop
  | [] => True
  | i::l => f i = false ∧ fresh (Trace.toggle f i) l

theorem flag_step (t : Test m A) (f : Settings) (x : State m A) (i : Flag) :
    Route.set t (Trace.toggle f i) x = toggle (Route.set t f x) (flag t i) := by
  conv => rhs; rw [← write_view t (toggle _ _)]
  rw [step_flag]; simp only [Route.set,view_write]

theorem flags {f : Settings} {l : List Flag} {x : State m A}
    (op : fresh f l) (h : Turns t d.motion.Strict x f l) :
    Runs d (coord t .z) u (time.rest (Route.set t f x))
      (time.rest (Route.set t (advance f l) x)) (l.map (flag t)) := by
  induction l generalizing f with
  | nil => exact .done _
  | cons i l ih =>
    have a := full (u:=u) (flag_ne t i .z)
      (by simpa only [Route.set,write_flag] using op.1) h.1
    rw [← flag_step] at a
    exact a.append (ih op.2 h.2)

def frozen (t : Test m A) (u : Time) (x : State m A) (f : Settings) :=
  Solid.put (time.rest (Route.set t f x)) (coord t .z) u

def Across (t : Test m A) (d : Solid (N t + 16)) (u : Time)
    (x : State m A) (f : Settings) : List Flag → Prop
  | [] => True
  | i::l => increase d (frozen t u x f) (flag t i) time.start time.finish ∧
      Across t d u x (Trace.toggle f i) l

theorem across {f : Settings} {l : List Flag} {x : State m A}
    (op : fresh f l) (h : Across t d u x f l) :
    Runs d (coord t .z) u (frozen t u x f)
      (frozen t u x (advance f l)) (l.map (flag t)) := by
  induction l generalizing f with
  | nil => exact .done _
  | cons i l ih =>
    have off : f i = false := op.1
    have a : frozen t u x f (flag t i) = time.start := by
      simp [frozen,Solid.put,Clock.rest,Route.set,off]
    have b : frozen t u x (Trace.toggle f i) (flag t i) = time.finish := by
      simp [frozen,Solid.put,Clock.rest,Route.set,Trace.toggle,off]
    refine .step (segment ?_ ?_ ?_) ?_ (ih op.2 h.2)
    · rw [a,b]; exact h.1
    · rw [a,b]; exact zero_lt_one
    · intro k hk
      rw [frozen,frozen,flag_step]
      simp [Solid.put,Clock.rest,toggle,hk]
    · simp [Solid.Piece,a,b]

def diff {n : Nat} (x y : Pose n) (l : List (Fin n)) :=
  l.filter (fun r => x r != y r)

theorem fill {f : Settings} (h : Free t d.motion.Strict f)
    (x y : Sites t) (s : (view t x).flag = f) (e : (view t y).flag = f)
    (equal : x j = y j) (mono : ∀ i, x i = true → y i = true) :
    Runs d j u (time.rest x) (time.rest y) (diff x y (List.finRange _)) := by
  suffices ∀ l : List (Fin (N t+16)), l.Nodup → (∀ i, i ∉ l → x i = y i) →
      Runs d j u (time.rest x) (time.rest y) (diff x y l) from
    this (List.finRange _) (List.nodup_finRange _) (by simp)
  intro l
  induction l generalizing x with
  | nil =>
    intro _ k
    have eq : x = y := funext (fun i => k i (by simp))
    rw [eq];exact .done _
  | cons r l ih =>
    intro nd k
    obtain ⟨nr,nl⟩ := List.nodup_cons.mp nd
    by_cases eq : x r = y r
    · rw [diff,List.filter_cons_of_neg (by simp [eq])]
      exact ih x s equal mono nl (fun i hi => by
        by_cases m : i = r
        · exact m.symm ▸ eq
        · exact k i (by simp [hi,m]))
    have ne : r ≠ j := fun e => eq (e.symm ▸ equal)
    have lo : x r = false := by cases m : x r <;> simp_all
    have hi : y r = true := by cases m : y r <;> simp_all
    have p : d.motion.Strict x r ∧ (view t (toggle x r)).flag = f := by
      rcases cover t r with ⟨name,rfl⟩|⟨a,rfl⟩
      · exact False.elim (eq (congrFun (s.trans e.symm) name))
      exact ⟨h x s a lo,(step_slot t x a).1.trans s⟩
    have tail : diff x y l = diff (toggle x r) y l := by
      apply List.filter_congr
      intro k hk
      have n : k ≠ r := fun p => nr (p ▸ hk)
      simp [toggle,n]
    change Runs _ _ _ _ _ (List.filter _ (r::l))
    rw [List.filter_cons_of_pos (by simp [eq])]
    change Runs _ _ _ _ _ (r :: diff x y l)
    rw [tail]
    refine (full ne lo p.1).append (ih _ p.2 ?_ ?_ nl ?_)
    · simp [toggle,Ne.symm ne,equal]
    · intro i h'
      by_cases b : i = r
      · exact b.symm ▸ hi
      · exact mono i (by simpa [toggle,b] using h')
    · intro i h'
      by_cases b : i = r
      · subst i;simp [toggle,lo,hi]
      · simpa [toggle,b] using k i (by simp [b,h'])

end
end Bloom.Plan
