import Blooming.SearchQuestions
import Blooming.SearchNext

namespace Bloom.Search.Binary.Gen
open Complexity
open ConvexUnfolding.SectionI.Reg (rep)
open Bridge

variable {A : Type} {w : A → Word} {n : A → Nat}
   {r : ∀ x, Raw (n x)} {s z : ∀ x, Pose (n x)} {i : ∀ x, Fin (n x)}

theorem pick {k : Nat} (a : Pose k) (j : Fin k) :
    ((List.finRange k).flatMap (fun h =>
      if [a h] = [toggle a j h] then [] else rep h.val)) = rep j.val := by
  let F (h : Fin k) := if [a h] = [toggle a j h] then [] else rep h.val
  have ne (h) (e : h ≠ j) : F h = [] := by simp [F,toggle,e]
  have none (l : List (Fin k)) (hi : j ∉ l) : l.flatMap F = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun h hmem => ne h (by rintro rfl; contradiction)
  have go (l : List (Fin k)) (d : l.Nodup) (h : j ∈ l) : l.flatMap F = rep j.val := by
    induction l with
    | nil => contradiction
    | cons v vs ih =>
      rw [List.nodup_cons] at d
      rw [List.flatMap_cons]
      by_cases e : v = j
      · subst v
        rw [none vs d.1,List.append_nil]
        simp [F,toggle]
      rw [ne v e,List.nil_append]
      exact ih d.2 ((List.mem_cons.mp h).resolve_left (Ne.symm e))
  exact go _ (List.nodup_finRange k) (List.mem_finRange j)

theorem changed (l : Len w n) (a : Mask w s) (b : Mask w z)
    (h : ∀ x, candidate (s x) (z x) = some (i x)) : Idx w i := by
  have av := Mask.test (w:=more w n) (n:=fun x : Mark n => n x.1)
    (s:=fun x => s x.1) (j:=fun x => x.2) (a.lift n) (idx w n)
  have bv := Mask.test (w:=more w n) (n:=fun x : Mark n => n x.1)
    (s:=fun x => z x.1) (j:=fun x => x.2) (b.lift n) (idx w n)
  apply Fast.change (loop l ((Fast.eq av bv).branch (Fast.const []) (idx w n)))
  intro x
  simp only [decide_eq_true_eq,(candidate_eq ..).mp (h x)]
  exact pick (s x) (i x)

def prepared {n : Nat} (m : Mode) (l : Nat) (r : Raw n) (a b : Pose n) : Word :=
  match candidate a b with
  | none => []
  | some j => (batch m r a j).take (limit l)

theorem Source.choose (u : Source w r) (a : Mask w s) (b : Mask w z)
    (t : Bit w (fun x => (candidate (s x) (z x)).isSome))
    {k : A → Nat} (l : Len w k) (m : Mode) :
    Fast w (fun x => prepared m (k x) (r x) (s x) (z x)) := by
  let D := {x : A // (candidate (s x) (z x)).isSome = true}
  let p : D → A := Subtype.val
  let j (y : D) := (candidate (s (p y)) (z (p y))).get y.property
  have h (y : D) : candidate (s (p y)) (z (p y)) = some (j y) :=
    (Option.some_get y.property).symm
  have v := Fast.self (fun x => w (p x))
  have u' := u.via p v
  have a' := a.via p v
  have j' := changed (i:=j) u'.width a' (b.via p v) h
  obtain ⟨g,gp,hg⟩ := (u'.questions a' j' m).take (cap (l.via p v))
  apply Fast.change (t.branch ((Fast.self w).call gp) (Fast.const []))
  intro x
  cases e : candidate (s x) (z x) with
  | none => simp [prepared,e]
  | some i =>
    let y : D := ⟨x, by simp [e]⟩
    have eq : j y = i := Option.some.inj ((h y).symm.trans e)
    have ge := hg y
    simp only [eq] at ge
    simpa [prepared,e,y,p] using ge

end Bloom.Search.Binary.Gen
