import Blooming.MeshCells

namespace Bloom.Mesh.Frame
open Envelope
noncomputable section
variable {n : Nat} (f : Frame n) {r d h a κ : ℝ}

theorem height_line (k : Nat) (r : ℝ) : IsLine (f.height k r) := by
  intro x y t
  unfold height
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    simp only [sumTo]
    rw [ih]
    split <;> ring

def test (a d : ℝ) := d+a*f.height n 830 d
def foot (a : ℝ) := root (f.test a) 0 1

theorem last_panel (l : 788 ≤ r) (u : r ≤ 832) :
    (∀ k ≤ n, f.height n r d ≤ f.height k r d) ↔ (∀ i, d ≤ f.D r i) := by
  let g := f.slice l u
  have t : g.Active d n ↔ ∀ i, d ≤ f.D r i := by
    rw [g.exact_cell]
    exact ⟨fun p i => p.2.1 i i.isLt,fun e =>
      ⟨le_rfl,fun i _ => e i,fun i h => False.elim (i.isLt.not_ge h)⟩⟩
  rw [← t]
  constructor
  · intro a
    refine ⟨le_rfl,fun k h => ?_⟩
    unfold g
    rw [f.level,f.level]
    exact a k h
  · intro a k h
    rw [← f.level l u,← f.level l u]
    exact a.2 k h

namespace Small
variable {f : Frame n} (s : f.Small a κ)
include s

theorem foot_test : Bracket (f.test a) 0 1 := by
  have v : 788 ≤ (830:ℝ) := by norm_num
  have u : (830:ℝ) ≤ 832 := by norm_num
  have i := f.center_band (r:=830) (by norm_num) u
  refine ⟨?_,?_,?_,by norm_num⟩
  · intro x y t
    unfold test
    rw [f.height_line n 830 x y t];ring
  · have a0 : f.height n 830 0 ≤ 0 :=
      (f.last_panel v u).mpr (fun j => by linarith only [(i j).1]) 0 (Nat.zero_le _)
    unfold test
    rw [zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos s.side.le a0
  · have b := (abs_le.mp (f.bound v u le_rfl (d:=1) (by norm_num) (by norm_num))).1
    have c := mul_le_mul_of_nonneg_right s.upper f.mass_nonneg
    unfold test
    linarith only [mul_le_mul_of_nonneg_left b s.side.le,c,s.budget,s.one]

theorem near : 0 ≤ f.foot a ∧ f.foot a ≤ 18*f.mass := by
  have t := s.foot_test
  have g : f.foot a + a*f.height n 830 (f.foot a) = 0 := t.zero
  have b := (abs_le.mp (f.bound (r:=830) (d:=f.foot a) (by norm_num) (by norm_num)
    le_rfl (by unfold foot;linarith only [t.range.1])
    (by unfold foot;linarith only [t.range.2]))).1
  have c := mul_le_mul_of_nonneg_right s.upper f.mass_nonneg
  exact ⟨t.range.1,by linarith only [mul_le_mul_of_nonneg_left b s.side.le,c,g]⟩

theorem guard_set :
    (f.Feasible a κ r d h ∧ h = f.height n r d ∧ h = f.guard κ r d) ↔
    (r = 830 ∧ h = f.height n 830 d ∧ f.foot a ≤ d ∧ ∀ i, d ≤ f.D 830 i) := by
  have t := f.last_panel (r:=830) (d:=d) (by norm_num) (by norm_num)
  constructor
  · rintro ⟨p,rfl,z⟩
    have e : κ*(r-830) = 0 := by unfold guard at z;linarith only [z]
    have k := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left s.pos.ne')
    subst r
    exact ⟨rfl,rfl,(s.foot_test.sign d).2.1.mp p.side,t.mp p.data⟩
  · rintro ⟨rfl,rfl,v,w⟩
    have e : f.height n 830 d = f.guard κ 830 d := by simp [guard]
    exact ⟨⟨(s.foot_test.sign d).2.1.mpr v,t.mpr w,e.le⟩,rfl,e⟩

theorem guard_interval (i : Fin n) (z : i.val+1 = n) :
    5 < f.D 830 i - f.foot a ∧
    ∀ d, (f.Feasible a κ 830 d (f.height n 830 d) ↔ f.foot a ≤ d ∧ d ≤ f.D 830 i) := by
  have p : (788:ℝ) ≤ 830 := by norm_num
  have q : (830:ℝ) ≤ 832 := by norm_num
  constructor
  · rw [f.line]
    have h : 38 < 830-f.start i := by linarith only [(f.band i).2]
    have b := (f.inc i).1
    linarith only [s.near.2,s.budget,s.one,b,
      mul_lt_mul_of_pos_right h (show 0 < f.slope i by linarith only [b])]
  · intro d
    constructor
    · intro a
      have v := s.guard_set.mp ⟨a,rfl,by simp [guard]⟩
      exact ⟨v.2.2.1,v.2.2.2 i⟩
    · rintro ⟨l,u⟩
      have e (j : Fin n) : d ≤ f.D 830 j := by
        rcases lt_or_eq_of_le (show j ≤ i by omega) with h|h
        · exact u.trans (f.strict _ p q j i h).le
        · rwa [h]
      exact (s.guard_set.mpr ⟨rfl,rfl,l,e⟩).1

theorem guard_inner (l : f.foot a < d) (u : ∀ i, d < f.D 830 i) :
    0 < d+a*f.height n 830 d ∧ f.Unique n 830 d ∧
    f.height n 830 d = f.guard κ 830 d := by
  have k := s.foot_test.mono l
  have v : f.test a (f.foot a) = 0 := s.foot_test.zero
  rw [v] at k
  exact ⟨k,f.unique_of_cell (by norm_num) (by norm_num) le_rfl (fun i _ => u i)
    (fun i h => False.elim (i.isLt.not_ge h)),by simp [guard]⟩

end Small
end
end Bloom.Mesh.Frame
