import Blooming.BitMachineAccess
import Blooming.SearchNumbers
import Blooming.DeriveImport

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredIteration
open SectionI.Reg (rep)

noncomputable section
variable {A B T : Type} {w f g : A → Word}

theorem first (p : Fast w (fun x => pairWords (f x) (g x))) : Fast w f :=
  (p.call firstWord_polyTime).change fun _ => firstWord_pair _ _
theorem second (p : Fast w (fun x => pairWords (f x) (g x))) : Fast w g :=
  (p.call secondWord_polyTime).change fun _ => secondWord_pair _ _

def mark [Fintype T] (t : T) : Word := rep (Fintype.equivFin T t).val

theorem mark_length [Fintype T] (t : T) : (mark t).length ≤ Fintype.card T := by
  simp only [mark,rep,List.length_replicate]
  exact (Fintype.equivFin T t).isLt.le

theorem mark_inj [Fintype T] : Function.Injective (mark (T:=T)) := by
  intro x y h
  apply (Fintype.equivFin T).injective
  apply Fin.ext
  simpa [mark,rep] using congrArg List.length h

abbrev Knows [Fintype T] (w : A → Word) (t : A → T) := Fast w (fun x => mark (t x))

theorem dispatch [Fintype T] {t : A → T} {e : T → Word} (inj : Function.Injective e)
    (h : Fast w (fun x => e (t x))) (u : T → A → Word)
    (p : ∀ a, Fast w (u a)) : Fast w (fun x => u (t x) x) := by
  classical
  suffices ∀ S : List T, ∃ f, Fast w f ∧ ∀ x, t x ∈ S → f x = u (t x) x by
    obtain ⟨_,q,a⟩ := this (Finset.univ.toList)
    exact q.change fun x => a x (by simp)
  intro S
  induction S with
  | nil => exact ⟨_,Fast.const [],fun _ h => by contradiction⟩
  | cons a S ih =>
    obtain ⟨f,pf,q⟩ := ih
    refine ⟨_,(h.eq (Fast.const (e a))).branch (p a) pf,fun x hx => ?_⟩
    by_cases eq : t x = a
    · simp [eq]
    have ne := mt (@inj (t x) a) eq
    simpa [ne] using q x ((List.mem_cons.mp hx).resolve_left eq)

theorem casesFast [Fintype T] {t : A → T} (h : Knows w t) (u : T → A → Word)
    (p : ∀ a, Fast w (u a)) : Fast w (fun x => u (t x) x) := dispatch mark_inj h u p

theorem changeTag [Fintype T] [Fintype B] {t : A → T} (h : Knows w t) (u : T → B) :
    Knows w (fun x => u (t x)) := casesFast h (fun a _ => mark (u a)) fun _ => Fast.const _

theorem knowsPair [Fintype T] [Fintype B] {t : A → T} {u : A → B}
    (h : Knows w t) (j : Knows w u) : Knows w (fun x => (t x,u x)) :=
  casesFast h (fun a x => mark (a,u x)) fun a => changeTag j (Prod.mk a)

theorem iterateFast {e : B → Word} {step : B → B} {start : A → B} {n : A → Nat}
    (h : Fast e (fun x => e (step x))) (d : Nat) (bound : ∀ x, (e (step x)).length ≤ (e x).length + d)
    (init : Fast w (fun x => e (start x))) (count : Len w n) :
    Fast w (fun x => e (step^[n x] (start x))) := by
  obtain ⟨p,hp,ep⟩ := h
  let f (v : Word) := (p v).take (v.length + d)
  have poly : PolyTime f := by
    exact Fast.done ((Fast.self id).call hp |>.take ((Fast.self id).len.add (Len.const d)))
  have shrink (v : Word) : (f v).length ≤ v.length + d := by simp [f]
  have iter_ok (k : Nat) (x : B) : iter f k (e x) = e (step^[k] x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      have a : f (e x) = e (step x) := by unfold f; rw [ep,List.take_of_length_le (bound x)]
      rw [iter_succ,a,ih,Function.iterate_succ_apply]
  obtain ⟨r,pr,er⟩ := init
  obtain ⟨s,ps,es⟩ := count
  refine ⟨_,iterateWith_polyTime f r s (iterateWord_polyTime_of_additive f poly d shrink) pr ps,?_⟩
  intro x
  simp only [iterateWith,er,es,rep,List.length_replicate,iter_ok]

end
end Bloom.Search.RealSpace.Radical.Uniform
