import Blooming.Axis

namespace Bloom.Envelope
open Cert Cert.Ref Cert.Ref.Axes
noncomputable section
variable {n : Nat}

structure Slice (n : Nat) where
  D : Fin n → ℝ
  slope : Fin n → ℝ
  pos : ∀ i, 0 < slope i
  desc : ∀ i j, i < j → D j < D i

namespace Slice
variable (s : Slice n) (d : ℝ)
def jump (i : Fin n) := s.slope i * (d - s.D i)

def level : Nat → ℝ
  | 0 => 0
  | j+1 => level j + if h : j < n then s.jump d ⟨j,h⟩ else 0

theorem step (i : Fin n) : s.level d (i.val+1) = s.level d i.val + s.jump d i := by
  rw [level,dite_eq_left i.isLt]

def Active (k : Nat) : Prop := k ≤ n ∧ ∀ j ≤ n, s.level d k ≤ s.level d j

def Cell (k : Nat) : Prop :=
  k ≤ n ∧ (∀ i : Fin n, i.val < k → d ≤ s.D i) ∧
    (∀ i : Fin n, k ≤ i.val → s.D i ≤ d)

theorem mono {a b : Nat} (h : a ≤ b) (v : b ≤ n)
    (u : ∀ i : Fin n, a ≤ i.val → i.val < b → s.D i ≤ d) :
    s.level d a ≤ s.level d b := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ j ih =>
    by_cases e : a = j+1
    · rw [e]
    have r := ih (by omega) (by omega) (fun i l k => u i l (by omega))
    let i : Fin n := ⟨j,by omega⟩
    have t : 0 ≤ s.jump d i :=
      mul_nonneg (s.pos i).le (sub_nonneg.mpr (u i (by simp [i];omega) (by simp [i])))
    exact r.trans ((le_add_of_nonneg_right t).trans_eq (s.step d i).symm)

theorem anti {a b : Nat} (h : a ≤ b) (v : b ≤ n)
    (u : ∀ i : Fin n, a ≤ i.val → i.val < b → d ≤ s.D i) :
    s.level d b ≤ s.level d a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ j ih =>
    by_cases e : a = j+1
    · rw [e]
    have r := ih (by omega) (by omega) (fun i l k => u i l (by omega))
    let i : Fin n := ⟨j,by omega⟩
    have t : s.jump d i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (s.pos i).le (sub_nonpos.mpr (u i (by simp [i];omega) (by simp [i])))
    exact (s.step d i).trans_le ((add_le_of_nonpos_right t).trans r)

theorem exact_cell (k : Nat) : s.Active d k ↔ s.Cell d k := by
  constructor
  · rintro ⟨b,f⟩
    refine ⟨b,fun i a => ?_,fun i a => ?_⟩
    · let j : Fin n := ⟨k-1,by omega⟩
      have e := s.step d j
      rw [show j.val+1=k by dsimp [j]; omega] at e
      have y : s.jump d j ≤ 0 := by linarith only [e,f j.val j.isLt.le]
      have g : d ≤ s.D j := le_of_not_gt fun h =>
        (mul_pos (s.pos j) (sub_pos.mpr h)).not_ge y
      rcases lt_or_eq_of_le (show i ≤ j from by change i.val ≤ k-1;omega) with u|u
      · exact g.trans (s.desc i j u).le
      · rwa [u]
    · let j : Fin n := ⟨k,by omega⟩
      have y : 0 ≤ s.jump d j := by
        have l := f (j.val+1) j.isLt
        change s.level d j.val ≤ _ at l
        rwa [s.step,le_add_iff_nonneg_right] at l
      have g : s.D j ≤ d := le_of_not_gt fun h =>
        (mul_neg_of_pos_of_neg (s.pos j) (sub_neg.mpr h)).not_ge y
      rcases lt_or_eq_of_le (show j ≤ i from a) with u|u
      · exact (s.desc j i u).le.trans g
      · rwa [← u]
  · rintro ⟨b,l,r⟩
    refine ⟨b,fun j v => ?_⟩
    rcases le_total j k with h|h
    · exact s.anti d h b fun i _ y => l i y
    · exact s.mono d h v fun i x _ => r i x

theorem at_break (i : Fin n) (k : Nat) :
    s.Active (s.D i) k ↔ k = i.val ∨ k = i.val+1 := by
  rw [s.exact_cell]
  constructor
  · rintro ⟨_,l,r⟩
    by_cases e : k < i.val
    · let j : Fin n := ⟨k,by omega⟩
      exact False.elim ((s.desc j i e).not_ge (r j le_rfl))
    by_cases u : i.val+1 < k
    · let j : Fin n := ⟨i.val+1,by omega⟩
      exact False.elim ((s.desc i j (by change i.val < i.val+1;omega)).not_ge (l j u))
    omega
  · intro e
    refine ⟨by omega,fun j a => ?_,fun j a => ?_⟩
    · rcases lt_or_eq_of_le (show j ≤ i by omega) with t|t
      · exact (s.desc j i t).le
      · rw [t]
    · rcases lt_or_eq_of_le (show i ≤ j by omega) with t|t
      · exact (s.desc i j t).le
      · rw [t]

def W (U : ℝ) := s.level d n - U
def panel (U : ℝ) (k : Nat) := s.Active d k ∧ s.level d k ≤ s.W d U
def guard (U : ℝ) := ∀ j ≤ n, s.W d U ≤ s.level d j
def gap (k : Nat) := s.level d n - s.level d k

theorem transition {k : Nat} (a : s.Active d k) (U : ℝ) :
    0 ≤ s.gap d k ∧ (s.panel d U k ↔ U ≤ s.gap d k) ∧
      (s.guard d U ↔ s.gap d k ≤ U) := by
  refine ⟨sub_nonneg.mpr (a.2 n le_rfl),?_,?_⟩
  · unfold panel W gap
    exact ⟨fun g => by linarith only [g.2],fun g => ⟨a,by linarith only [g]⟩⟩
  · unfold guard W gap
    exact ⟨fun h => by linarith only [h k a.1], fun h j b => by linarith only [h,a.2 j b]⟩

theorem boundary (i : Fin n) (U : ℝ) :
    (s.guard (s.D i) U ↔ s.gap (s.D i) i.val ≤ U) ∧
    ∀ k, s.panel (s.D i) U k ↔ (k=i.val ∨ k=i.val+1) ∧ U ≤ s.gap (s.D i) i.val := by
  have a := (s.at_break i i.val).mpr (.inl rfl)
  refine ⟨(s.transition _ a U).2.2,fun k => ?_⟩
  unfold panel
  rw [s.at_break]
  have e := s.step (s.D i) i
  simp [jump] at e
  unfold W gap
  constructor
  · rintro ⟨h,l⟩
    refine ⟨h,?_⟩
    rcases h with rfl|rfl <;> linarith
  · rintro ⟨h,l⟩
    refine ⟨h,?_⟩
    rcases h with rfl|rfl <;> linarith

end Slice
end
end Bloom.Envelope
