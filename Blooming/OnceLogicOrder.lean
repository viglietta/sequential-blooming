import Angles
import Blooming.OnceLogicResult

namespace Bloom.Once
variable {n : Nat} {L : Pose n → Fin n → Prop} {s : Pose n}

def Runs (legal : Pose n → Fin n → Prop) (x : Pose n) : List (Fin n) → Prop
  | [] => True
  | i :: is => legal x i ∧ Runs legal (toggle x i) is

def Remaining (x : Pose n) (l : List (Fin n)) :=
  l.Nodup ∧ ∀ j, j ∈ l ↔ x j = false

private theorem empty : Remaining s [] ↔ s = flat n := by
  simp only [Remaining,List.nodup_nil,true_and,List.not_mem_nil,false_iff,
    Bool.not_eq_false]
  exact ⟨fun h => funext h,by rintro rfl _; rfl⟩

private theorem step {i : Fin n} {l : List (Fin n)} :
    Remaining s (i::l) ↔ s i = false ∧ Remaining (toggle s i) l := by
  constructor
  · rintro ⟨nd,mem⟩
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have off := (mem i).mp (by simp)
    refine ⟨off,nodup,fun j => ?_⟩
    by_cases e : j = i
    · subst j
      simp [fresh,toggle,off]
    · simpa [e,toggle] using mem j
  · rintro ⟨off,nd,mem⟩
    have fresh : i ∉ l := by simpa [toggle,off] using mem i
    refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,fun j => ?_⟩
    by_cases e : j = i
    · subst j
      simp [off]
    · simpa [e,toggle] using mem j

theorem scheduled :
    Walk (Motion.Arc (only L)) s (flat n) ↔ ∃ l, Remaining s l ∧ Runs L s l := by
  constructor
  · intro p
    generalize eq : flat n = z at p
    induction p with
    | stay x => exact ⟨[],empty.mpr eq.symm,trivial⟩
    | step e _ ih =>
      obtain ⟨i,rfl,off,legal⟩ := e
      obtain ⟨l,h,r⟩ := ih eq
      exact ⟨i::l,step.mpr ⟨off,h⟩,legal,r⟩
  · rintro ⟨l,h,r⟩
    induction l generalizing s with
    | nil =>
      rw [empty.mp h]
      exact .stay _
    | cons i is ih =>
      obtain ⟨off,k⟩ := step.mp h
      exact .step ⟨i,rfl,off,r.1⟩ (ih k r.2)

theorem order :
    Motion.Success (only L) ↔
      ∃ l : List (Fin n), l.Perm (List.finRange n) ∧ Runs L (folded n) l := by
  unfold Motion.Success
  rw [scheduled]
  apply exists_congr
  intro l
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨nd,m⟩
    exact (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
      (fun j => by simp [m,folded])
  intro p
  exact ⟨p.nodup_iff.mpr (List.nodup_finRange n),fun j => by rw [p.mem_iff];simp [folded]⟩

open Search PhysicalAngles Complexity

def Physical (d : Target.Drawing n) (mode : Mode) :=
  ∃ l : List (Fin n), l.Perm (List.finRange n) ∧ Runs (allowed d.solid mode) (folded n) l

theorem physical (d : Target.Drawing n) (mode : Mode) : Wins d mode ↔ Physical d mode := by
  have eq : Search.legal d.solid mode = allowed d.solid mode :=
    funext fun x => funext fun j => propext (same_turn d.promise.1 x j mode)
  unfold Wins Physical
  rw [eq]
  exact order

end Bloom.Once
