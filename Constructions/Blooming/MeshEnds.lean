import Blooming.MeshFrame
import Blooming.MeshLine

namespace Bloom.Mesh.Frame
open Envelope
noncomputable section
variable {n : Nat} (f : Frame n) {r : ℝ}

theorem D_affine (i : Fin n) : IsLine (fun r => f.D r i) := by
  intro x y t
  dsimp only
  rw [f.line,f.line,f.line]
  ring

theorem affine (k : Nat) (d : ℝ → ℝ) (h : IsLine d) :
    IsLine (fun r => f.height k r (d r)) := by
  unfold height
  intro x y t
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    simp only [sumTo]
    dsimp only at ih
    rw [ih]
    split
    · next hk =>
      have j := f.D_affine ⟨k,hk⟩ x y t
      dsimp only at j
      rw [h x y t,j]
      ring
    · ring

def C (a : ℝ) (i : Fin n) (r : ℝ) := f.D r i + a*f.ridge i r
def W (κ : ℝ) (i : Fin n) (r : ℝ) := κ*(r-830) - f.diff i r
def left (a : ℝ) (i : Fin n) := root (f.C a i) 788 832
def right (κ : ℝ) (i : Fin n) := root (f.W κ i) 788 832

theorem C_line (a : ℝ) (i : Fin n) : IsLine (f.C a i) := by
  intro x y t
  have d := f.D_affine i x y t
  have g := f.affine i.val (fun r => f.D r i) (f.D_affine i) x y t
  dsimp only at d g
  unfold C ridge
  rw [g,d]
  ring

theorem W_line (κ : ℝ) (i : Fin n) : IsLine (f.W κ i) := by
  intro x y t
  have g := f.affine i.val (fun r => f.D r i) (f.D_affine i) x y t
  have w := f.affine n (fun r => f.D r i) (f.D_affine i) x y t
  dsimp only at g w
  unfold W diff ridge
  rw [w,g]
  ring

theorem active (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) :
    (f.slice l u).Active (f.D r i) i.val :=
  ((f.slice l u).at_break i i.val).mpr (.inl rfl)

theorem minimum (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) (k : Nat) (v : k ≤ n) :
    f.ridge i r ≤ f.height k r (f.D r i) := by
  have t := (f.active l u i).2 k v
  rwa [f.level,f.level] at t

theorem ridge_bound (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) :
    -(9*f.mass) ≤ f.ridge i r ∧ f.ridge i r ≤ 0 := by
  have h := f.size l u i
  exact ⟨(abs_le.mp (f.bound l u i.isLt.le h.1.le h.2.le)).1,
    f.minimum l u i 0 (Nat.zero_le _)⟩

theorem diff_bound (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) :
    0 ≤ f.diff i r ∧ f.diff i r ≤ 18*f.mass := by
  have h := f.size l u i
  have b := (abs_le.mp (f.bound l u le_rfl h.1.le h.2.le)).2
  unfold diff
  exact ⟨sub_nonneg.mpr (f.minimum l u i n le_rfl),
    by linarith only [b,(f.ridge_bound l u i).1]⟩

theorem D_left (i : Fin n) : f.D 788 i < 0 := by
  rw [f.line]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (f.band i).1) (by linarith only [(f.inc i).1])

theorem D_right (i : Fin n) : 6 < f.D 832 i := by
  rw [f.line]
  have g : 40 < 832-f.start i := by linarith only [(f.band i).2]
  linarith only [(f.inc i).1,mul_lt_mul_of_pos_right g
    (show 0 < f.slope i by linarith only [(f.inc i).1])]

structure Small (a κ : ℝ) : Prop where
  side : 0 < a
  upper : a ≤ 2
  pos : 0 < κ
  one : κ ≤ 1
  budget : f.mass ≤ κ/4096

namespace Small
variable {f : Frame n} {a κ : ℝ} (s : f.Small a κ)
include s

theorem C_bound (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) :
    f.D r i - 18*f.mass ≤ f.C a i r ∧ f.C a i r ≤ f.D r i := by
  have h := f.ridge_bound l u i
  unfold C
  have w := mul_le_mul_of_nonneg_left h.1 s.side.le
  have t := mul_le_mul_of_nonneg_right s.upper f.mass_nonneg
  exact ⟨by linarith only [w,t],add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos s.side.le h.2)⟩

theorem atC (i : Fin n) : Bracket (f.C a i) 788 832 := by
  have x := s.C_bound (r:=788) le_rfl (by norm_num) i
  have y := s.C_bound (r:=832) (by norm_num) le_rfl i
  exact ⟨f.C_line a i, x.2.trans (f.D_left i).le,
    by linarith only [y.1,f.D_right i,s.one,s.budget],by norm_num⟩

theorem atW (i : Fin n) : Bracket (f.W κ i) 788 832 := by
  have x := f.diff_bound (r:=788) le_rfl (by norm_num) i
  have y := f.diff_bound (r:=832) (by norm_num) le_rfl i
  refine ⟨f.W_line κ i,?_,?_,by norm_num⟩
  · unfold W
    linarith only [x.1,s.pos]
  · unfold W
    linarith only [y.2,s.pos,s.budget]

theorem transverse (i : Fin n) {x y : ℝ} (h : x < y) :
    (y-x)/8 < f.C a i y - f.C a i x ∧
    (y-x)*κ/2 < f.W κ i y - f.W κ i x := by
  have c := (s.atC i).gradient x y
  have w := (s.atW i).gradient x y
  have k : 11/2 < f.C a i 832 - f.C a i 788 := by
    linarith only [(s.atC i).lo,(s.C_bound (r:=832) (by norm_num) le_rfl i).1,
      f.D_right i,s.one,s.budget]
  have v : 22*κ < f.W κ i 832 - f.W κ i 788 := by
    unfold W
    linarith only [(f.diff_bound (r:=788) le_rfl (by norm_num) i).1,
      (f.diff_bound (r:=832) (by norm_num) le_rfl i).2,s.pos,s.budget]
  exact ⟨by linarith only [c,mul_lt_mul_of_pos_left k (sub_pos.mpr h)],
    by linarith only [w,mul_lt_mul_of_pos_left v (sub_pos.mpr h)]⟩

theorem left_shift (i : Fin n) :
    f.start i ≤ f.left a i ∧ f.left a i - f.start i ≤ 113*f.mass := by
  have c := s.atC i
  have z : f.C a i (f.left a i) = 0 := c.zero
  have w := s.C_bound (r:=f.left a i) c.range.1 c.range.2.le i
  rw [z,f.line] at w
  have b := (f.inc i).1
  have g : 0 ≤ f.left a i-f.start i := nonneg_of_mul_nonneg_left w.2 (by linarith)
  have k := mul_le_mul_of_nonneg_left b.le g
  exact ⟨sub_nonneg.mp g,by linarith only [w.1,k,f.mass_nonneg]⟩

theorem right_shift (i : Fin n) :
    830 ≤ f.right κ i ∧ κ*(f.right κ i-830) ≤ 18*f.mass := by
  have w := s.atW i
  have z : κ*(f.right κ i-830) = f.diff i (f.right κ i) := sub_eq_zero.mp w.zero
  have e := f.diff_bound w.range.1 w.range.2.le i
  rw [z]
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (e.1.trans_eq z.symm) s.pos),e.2⟩

theorem bounds (i : Fin n) : 788 < f.left a i ∧ f.left a i < 793 ∧
    830 ≤ f.right κ i ∧ f.right κ i < 831 := by
  have x := s.left_shift i
  have y := s.right_shift i
  refine ⟨(f.band i).1.trans_le x.1,?_,y.1,?_⟩
  · linarith only [(f.band i).2,x.2,s.budget,s.one]
  · apply lt_of_mul_lt_mul_left _ s.pos.le
    linarith only [y.2,s.budget,s.pos]
end Small
end
end Bloom.Mesh.Frame
