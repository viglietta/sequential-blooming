import Blooming.Envelope
namespace Bloom.Envelope
open Cert Cert.Ref.Axes
noncomputable section
variable {n : Nat}

structure Fan (n : Nat) where
  group : Fin n → Cert.Ref.Axes.Group
  data : Fin n → Data
  coeff : Fin n → ℝ
  pos : ∀ i, 0 < coeff i
  δ : ℝ
  positive : 0 < δ
  tiny : δ ≤ 1/10000
  fits : ∀ i, Brackets (domain (group i)) (data i)
  common : ∀ i j, same (data i) (data j)
  seq : ∀ i j, i < j → rank (group i) < rank (group j) ∨
    (group i = group j ∧ δ ≤ data j .b - data i .b ∧
      |data i .a-data j .a| ≤ δ/2500 ∧ |data i .c-data j .c| ≤ δ/2500)

namespace Fan
variable (f : Fan n) {r : ℝ}
def D (r : ℝ) (i : Fin n) := height (f.data i) r
def β (i : Fin n) := f.coeff i * val (f.data i) B
def slope (i : Fin n) := -val (f.data i) A / val (f.data i) B
def start (i : Fin n) := -val (f.data i) C / val (f.data i) A

theorem rising (i : Fin n) : 167/1000 < f.slope i ∧ f.slope i < 168/1000 :=
  (values (f.fits i)).2.2.2.2.1
theorem crossing (i : Fin n) : 788 < f.start i ∧ f.start i < 792 :=
  (values (f.fits i)).2.2.2.2.2

theorem line (i : Fin n) (r : ℝ) : f.D r i = (r-f.start i) * f.slope i := by
  have a : val (f.data i) A ≠ 0 := by linarith only [(values (f.fits i)).2.1.2]
  unfold D height start slope
  field_simp
  ring

theorem beta (i : Fin n) : 0 < f.β i :=
  mul_pos (f.pos i) (by linarith only [(values (f.fits i)).2.2.1.1])

theorem order (l : 788 ≤ r) (u : r ≤ 832) (i j : Fin n) (e : i < j) :
    999*f.δ/1000 < f.D r i - f.D r j :=
  ordered (f.fits i) (f.fits j) (f.common i j) l u f.positive f.tiny (f.seq i j e)

def perturbed (l : 788 ≤ r) (u : r ≤ 832) (z : Fin n → ℝ)
    (h : ∀ i, |z i-f.D r i| ≤ f.δ/4) : Slice n where
  D := z
  slope := f.β
  pos := f.beta
  desc := fun i j e => by
    linarith only [f.order l u i j e,(abs_le.mp (h i)).1,(abs_le.mp (h j)).2,f.positive]

def sectionAt (l : 788 ≤ r) (u : r ≤ 832) : Slice n :=
  f.perturbed l u (f.D r) (by intro i;rw [sub_self,abs_zero];linarith only [f.positive])

theorem interpolated (l : 788 ≤ r) (u : r ≤ 832) (d : ℝ) (i : Fin n) :
    (f.sectionAt l u).jump d i =
      f.coeff i * (val (f.data i) A * r + val (f.data i) B * d + val (f.data i) C) := by
  have b : val (f.data i) B ≠ 0 := by linarith only [(values (f.fits i)).2.2.1.1]
  change f.β i * (d-f.D r i) = _
  unfold β D height
  field_simp
  ring

theorem first_order (i j : Fin n) (a : i < j) : f.start i < f.start j := by
  have t := f.crossing j
  have h := f.order t.1.le (by linarith only [t.2]) i j a
  rw [f.line,f.line,sub_self,zero_mul,sub_zero] at h
  by_contra! e
  have g := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e)
    (show 0 ≤ f.slope i by linarith only [(f.rising i).1])
  linarith only [g,h,f.positive]

theorem size (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) : -1 < f.D r i ∧ f.D r i < 8 := by
  rw [f.line]
  have a := f.crossing i
  have b := f.rising i
  have g : 0 < f.slope i := by linarith only [b.1]
  constructor
  · linarith only [b.2,mul_lt_mul_of_pos_right
      (show -4 < r-f.start i by linarith only [l,a.2]) g]
  · linarith only [b.2,mul_lt_mul_of_pos_right
      (show r-f.start i < 44 by linarith only [u,a.1]) g]
end Fan
end
end Bloom.Envelope
