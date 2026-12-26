import Blooming.EnvelopeGuard
namespace Bloom.Envelope.Slice
noncomputable section
variable {n : Nat} (s : Slice n)

def cutoff (i : Fin n) := s.gap (s.D i) i.val

theorem cutoff_order (i j : Fin n) (h : i < j) : s.cutoff j < s.cutoff i := by
  have a := (s.at_break i i.val).mpr (.inl rfl)
  have b := a.2 j.val j.isLt.le
  have inc (m : Fin n) : s.jump (s.D j) m < s.jump (s.D i) m :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right (s.desc i j h) _) (s.pos m)
  have tail (k : Nat) (l : j.val < k) (v : k ≤ n) :
      s.level (s.D j) k - s.level (s.D j) j.val <
      s.level (s.D i) k - s.level (s.D i) j.val := by
    induction k with
    | zero => omega
    | succ k ih =>
      let m : Fin n := ⟨k,by omega⟩
      have e : m.val = k := rfl
      have r := s.step (s.D j) m
      have t := s.step (s.D i) m
      rw [e] at r t
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq|lt
      · rw [← eq] at r t ⊢
        linarith only [r,t,inc m]
      · linarith only [r,t,inc m,ih lt (by omega)]
  unfold cutoff gap
  linarith only [b,tail n j.isLt le_rfl]

theorem last_zero (i : Fin n) (l : i.val + 1 = n) : s.cutoff i = 0 := by
  have a := s.step (s.D i) i
  rw [l] at a
  simp [cutoff,gap,a,jump]

theorem first_positive (i : Fin n) (l : i.val+1 < n) : 0 < s.cutoff i := by
  let j : Fin n := ⟨i.val+1,l⟩
  have a := (s.at_break j j.val).mpr (.inl rfl)
  exact ((s.transition _ a 0).1).trans_lt (s.cutoff_order i j
    (show i.val < i.val+1 by omega))

theorem force {i j : Fin n} (h : i < j) {U : ℝ} (g : s.guard (s.D i) U)
    (k : Nat) : ¬ s.panel (s.D j) U k := by
  intro p
  exact (s.cutoff_order i j h).not_ge
    (((s.boundary i U).1.mp g).trans (((s.boundary j U).2 k).mp p).2)

end
end Bloom.Envelope.Slice
