import Blooming.EnvelopeOrder

namespace Bloom.Mesh
open Envelope
noncomputable section
variable {n : Nat}

def sumTo (w : Fin n → ℝ) : Nat → ℝ
  | 0 => 0
  | i+1 => sumTo w i + if h : i < n then w ⟨i,h⟩ else 0

theorem increment (w : Fin n → ℝ) (i : Fin n) :
    sumTo w (i.val+1) = sumTo w i.val + w i := by
  rw [sumTo,dite_eq_left i.isLt]

theorem compare {v w : Fin n → ℝ} (le : ∀ i, v i ≤ w i) (k : Nat) :
    sumTo v k ≤ sumTo w k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [sumTo,sumTo]
    apply add_le_add ih
    split
    · apply le
    · exact le_rfl

structure Frame (n : Nat) where
  D : ℝ → Fin n → ℝ
  β : Fin n → ℝ
  start : Fin n → ℝ
  slope : Fin n → ℝ
  pos : ∀ i, 0 < β i
  inc : ∀ i, 16/100 < slope i ∧ slope i < 17/100
  band : ∀ i, 788 < start i ∧ start i < 792
  line : ∀ i r, D r i = (r-start i)*slope i
  strict : ∀ r, 788 ≤ r → r ≤ 832 → ∀ i j, i < j → D r j < D r i

namespace Frame
variable (f : Frame n) {r : ℝ}

def mass := sumTo f.β n
def height (k : Nat) (r d : ℝ) := sumTo (fun i => f.β i*(d-f.D r i)) k
def ridge (i : Fin n) (r : ℝ) := f.height i.val r (f.D r i)
def diff (i : Fin n) (r : ℝ) := f.height n r (f.D r i) - f.ridge i r
def slice (l : 788 ≤ r) (u : r ≤ 832) : Slice n :=
  ⟨f.D r,f.β,f.pos,f.strict r l u⟩

theorem level (l : 788 ≤ r) (u : r ≤ 832) (k : Nat) (d : ℝ) :
    (f.slice l u).level d k = f.height k r d := by
  unfold height
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Slice.level,sumTo,ih]
    rfl

theorem cutoff (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) :
    (f.slice l u).cutoff i = f.diff i r := by
  rw [Slice.cutoff,Slice.gap,f.level,f.level]
  rfl

theorem size (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) :
    -1 < f.D r i ∧ f.D r i < 8 := by
  rw [f.line]
  have a := f.band i
  have b := f.inc i
  have g : 0 < f.slope i := by linarith only [b.1]
  constructor
  · linarith only [b.2,mul_lt_mul_of_pos_right
      (show -4 < r-f.start i by linarith only [l,a.2]) g]
  · linarith only [b.2,mul_lt_mul_of_pos_right
      (show r-f.start i < 44 by linarith only [u,a.1]) g]

theorem mass_mono : Monotone (sumTo f.β) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [sumTo]
  apply le_add_of_nonneg_right
  split
  · exact (f.pos _).le
  · exact le_rfl

theorem mass_nonneg : 0 ≤ f.mass := f.mass_mono (Nat.zero_le n)

theorem height_bound {k : Nat} (e : k ≤ n) {d R : ℝ} (p : 0 ≤ R)
    (h : ∀ i, |d - f.D r i| ≤ R) : |f.height k r d| ≤ R*f.mass := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (f.mass_mono e) p)
  unfold height
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    have u := ih (by omega)
    let i : Fin n := ⟨k,e⟩
    have a : |f.β i * (d-f.D r i)| ≤ R*f.β i := by
      rw [abs_mul,abs_of_pos (f.pos i),mul_comm R]
      exact mul_le_mul_of_nonneg_left (h i) (f.pos i).le
    rw [sumTo,sumTo,dite_eq_left (show k < n from e),dite_eq_left (show k < n from e),mul_add]
    exact (abs_add_le ..).trans (add_le_add u a)

theorem bound (l : 788 ≤ r) (u : r ≤ 832) {k : Nat} (e : k ≤ n)
    {d : ℝ} (a : -1 ≤ d) (b : d ≤ 8) : |f.height k r d| ≤ 9*f.mass := by
  refine f.height_bound e (by norm_num) fun i => ?_
  rw [abs_le]
  constructor <;> linarith only [f.size l u i,a,b]

theorem heights {d t : ℝ} (v : d ≤ t) (k : Nat) :
    f.height k r d ≤ f.height k r t :=
  compare (fun i => mul_le_mul_of_nonneg_left (sub_le_sub v le_rfl) (f.pos i).le) k

end Frame

def frame (f : Envelope.Fan n) : Frame n where
  D := f.D
  β := f.β
  start := f.start
  slope := f.slope
  pos := f.beta
  inc i := by constructor <;> linarith only [f.rising i]
  band := f.crossing
  line := f.line
  strict _ l u := (f.sectionAt l u).desc

theorem cost (f : Envelope.Fan n) : (frame f).mass ≤ sumTo f.coeff n := by
  apply compare
  intro i
  exact mul_le_of_le_one_right (f.pos i).le (by
    linarith only [(Cert.Ref.Axes.values (f.fits i)).2.2.1.2])

end
end Bloom.Mesh
