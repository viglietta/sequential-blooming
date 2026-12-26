import MotionResults
import BloomDecode

namespace Bloom.Results
open Complexity Search Target Dilate

def onceLanguage (mode : Mode) (w : Word) : Prop :=
  ∃ n, ∃ d : Drawing n, d.word = w ∧ Once.Wins d mode

def integerOnceLanguage (mode : Mode) (w : Word) : Prop :=
  ∃ n, ∃ d : Drawing n, d.word = w ∧ integerVertices d ∧ Once.Wins d mode

theorem once_word {n k : Nat} (d : Drawing n) (b : Drawing k)
    (e : d.word = b.word) (mode : Mode) : Once.Wins d mode ↔ Once.Wins b mode := by
  have r : d.record = b.record := Record.word_injective e
  cases d with
  | mk d p v exactD goodD promiseD =>
    cases b with
    | mk b q u exactB goodB promiseB =>
      cases r
      have a : Search.legal d mode = Search.legal b mode := by
        funext s i
        exact propext (not_iff_not.mp
          ((illegal_iff_exists_reals goodD mode s i).trans
            (illegal_iff_exists_reals goodB mode s i).symm))
      simp only [Once.Wins,a]

theorem onceLanguage_iff {n} (d : Drawing n) (mode : Mode) :
    onceLanguage mode d.word ↔ Once.Wins d mode := by
  constructor
  · rintro ⟨k,b,e,q⟩
    exact (once_word b d e mode).mp q
  · exact fun h => ⟨n,d,rfl,h⟩

theorem integerOnceLanguage_iff {n} (d : Drawing n) (mode : Mode) :
    integerOnceLanguage mode d.word ↔ integerVertices d ∧ Once.Wins d mode := by
  constructor
  · rintro ⟨k,b,e,h,q⟩
    have r : b.record = d.record := Record.word_injective e
    have v : b.vertices = d.vertices := congrArg Record.vertices r
    exact ⟨fun p hp => h p (v.symm ▸ hp),(once_word b d e mode).mp q⟩
  · exact fun h => ⟨n,d,rfl,h⟩

theorem once_total_reduction (A : Language) (cert : InNP A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∀ mode,
      (A w ↔ onceLanguage mode (f w)) ∧ (A w ↔ integerOnceLanguage mode (f w)) := by
  obtain ⟨f,p,h⟩ := once_reduction A cert
  refine ⟨f,p,fun w mode => ?_⟩
  obtain ⟨n,d,e,hz,_,q⟩ := h w
  have a : A w ↔ Once.Wins d mode := (q mode).trans (Once.physical d mode).symm
  rw [← e,onceLanguage_iff,integerOnceLanguage_iff,and_iff_right hz]
  exact ⟨a,a⟩

theorem once_hard (mode : Mode) :
    ∀ A : Language, InNP A → PolyRed A (onceLanguage mode) := by
  intro A cert
  obtain ⟨f,p,h⟩ := once_total_reduction A cert
  exact ⟨f,p,fun w => (h w mode).1⟩

theorem integer_once_hard (mode : Mode) :
    ∀ A : Language, InNP A → PolyRed A (integerOnceLanguage mode) := by
  intro A cert
  obtain ⟨f,p,h⟩ := once_total_reduction A cert
  exact ⟨f,p,fun w => (h w mode).2⟩

end Bloom.Results
