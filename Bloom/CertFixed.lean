import Bloom.CertWindow

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem grid_pos : (0 : K) < grid := pos_intCast_of_pos grid (by decide)

structure Root (K : Type) [Field K] [LE K] where
  sqrt : K → K
  positive : ∀ x, 0 ≤ x → 0 ≤ sqrt x
  square : ∀ x, 0 ≤ x → sqrt x * sqrt x = x

structure Fixed where
  val : Box
  ok : Bool
  deriving Repr

namespace Fixed

def integer (n : Int) : Fixed := ⟨const (n * grid),true⟩
def neg (a : Fixed) : Fixed := ⟨⟨-a.val.hi,-a.val.lo⟩,a.ok⟩
def add (a b : Fixed) : Fixed := ⟨a.val + b.val,a.ok && b.ok⟩
def sub (a b : Fixed) : Fixed := ⟨a.val - b.val,a.ok && b.ok⟩
def mul (a b : Fixed) : Fixed :=
  let p := a.val * b.val
  ⟨⟨p.lo / grid,-(-p.hi / grid)⟩,a.ok && b.ok⟩

def recip (a : Fixed) : Fixed :=
  let l := grid * grid / a.val.hi
  let h := -(-(grid * grid) / a.val.lo)
  ⟨⟨l,h⟩, a.ok && decide (0 < a.val.lo ∧ 0 ≤ l ∧ 0 ≤ h ∧
    l*a.val.hi ≤ grid*grid ∧ grid*grid ≤ h*a.val.lo)⟩

def inv (a : Fixed) : Fixed :=
  if a.val.hi < 0 then a.neg.recip.neg else a.recip

def sqrt (a : Fixed) : Fixed :=
  let l : Int := (a.val.lo*grid).toNat.sqrt
  let h : Int := (a.val.hi*grid).toNat.sqrt + 1
  ⟨⟨l,h⟩, a.ok && decide (0 ≤ a.val.lo ∧ 0 ≤ h ∧
    l*l ≤ a.val.lo*grid ∧ a.val.hi*grid ≤ h*h)⟩

def Holds (a : Fixed) (x : K) : Prop := a.ok = true → a.val.Holds (x*(grid : K))

variable {a b : Fixed} {x y : K}

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem holds_integer (n : Int) : (integer n).Holds (n : K) := by
  intro _
  rw [← Ring.intCast_mul]
  exact constant_holds _

theorem Holds.neg (ha : a.Holds x) : a.neg.Holds (-x) := by
  intro ok
  have h := ha ok
  change ((-a.val.hi : Int) : K) ≤ -x * (grid : K) ∧ -x * (grid : K) ≤ ((-a.val.lo : Int) : K)
  rw [Ring.intCast_neg,Ring.intCast_neg]
  unfold Box.Holds at h
  grind

theorem Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x+y) := by
  intro ok
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
  rw [Semiring.right_distrib]
  exact (ha l).add (hb r)

theorem Holds.sub (ha : a.Holds x) (hb : b.Holds y) : (a.sub b).Holds (x-y) := by
  intro ok
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
  rw [show (x-y)*(grid:K) = x*(grid:K)-y*(grid:K) from by grind]
  exact (ha l).sub (hb r)

theorem Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) := by
  intro ok
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
  have h := (ha l).mul (hb r)
  let p := a.val * b.val
  have f : p.lo / grid * grid ≤ p.lo := Int.ediv_mul_le _ (by decide)
  have c : p.hi ≤ -(-p.hi / grid) * grid := by
    have e := Int.ediv_mul_le (-p.hi) (b:=grid) (by decide)
    rw [Int.neg_mul]
    omega
  have e : x*y*(grid:K)*(grid:K) = x*(grid:K)*(y*(grid:K)) := by grind
  constructor
  · apply (mul_le_mul_iff_of_pos_right grid_pos).mp
    rw [e,← Ring.intCast_mul]
    exact le_trans (Box.cast_le f) h.1
  · apply (mul_le_mul_iff_of_pos_right grid_pos).mp
    rw [e,← Ring.intCast_mul]
    exact le_trans h.2 (Box.cast_le c)

theorem Holds.recip (ha : a.Holds x) : a.recip.Holds x⁻¹ := by
  intro ok
  simp only [Fixed.recip, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨ok,hp,hl,hh,f,c⟩ := ok
  obtain ⟨l,r⟩ := ha ok
  have hp' : 0 < x*(grid:K) := lt_of_lt_of_le (pos_intCast_of_pos _ hp) l
  have eq : x⁻¹*(grid:K)*(x*(grid:K)) = (grid:K)*(grid:K) := by
    have h : x ≠ 0 := by intro z; rw [z,Semiring.zero_mul] at hp'; exact lt_irrefl hp'
    have := Field.inv_mul_cancel h
    grind
  have f' := Box.cast_le (K := K) f
  have c' := Box.cast_le (K := K) c
  rw [Ring.intCast_mul,Ring.intCast_mul] at f' c'
  constructor
  · apply (mul_le_mul_iff_of_pos_right hp').mp
    rw [eq]
    exact le_trans (mul_le_mul_of_nonneg_left r (nonneg_intCast_of_nonneg _ hl)) f'
  · apply (mul_le_mul_iff_of_pos_right hp').mp
    rw [eq]
    exact le_trans c' (mul_le_mul_of_nonneg_left l (nonneg_intCast_of_nonneg _ hh))

theorem Holds.inv (ha : a.Holds x) : a.inv.Holds x⁻¹ := by
  unfold Fixed.inv
  split
  · simpa only [Field.inv_neg, AddCommGroup.neg_neg] using ha.neg.recip.neg
  · exact ha.recip

theorem square_le {x y : K} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  by_cases e : x ≤ y
  · exact e
  have p : y < x := by grind
  have q : 0 < x := lt_of_le_of_lt hy p
  have l := mul_le_mul_of_nonneg_left (le_of_lt p) hy
  have r := mul_lt_mul_of_pos_right p q
  grind

theorem Holds.sqrt (ha : a.Holds x) (s : Root K) : a.sqrt.Holds (s.sqrt x) := by
  intro ok
  simp only [Fixed.sqrt, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨ok,hp,hh,f,c⟩ := ok
  obtain ⟨l,r⟩ := ha ok
  have hp' : 0 ≤ x := by
    apply (mul_le_mul_iff_of_pos_right grid_pos).mp
    rw [Semiring.zero_mul]
    exact le_trans (nonneg_intCast_of_nonneg _ hp) l
  have h := s.positive x hp'
  have e := s.square x hp'
  have eq : s.sqrt x*(grid:K)*(s.sqrt x*(grid:K)) = x*(grid:K)*(grid:K) := by grind
  have f' := Box.cast_le (K := K) f
  have c' := Box.cast_le (K := K) c
  rw [Ring.intCast_mul,Ring.intCast_mul] at f' c'
  constructor
  · apply square_le (mul_nonneg h (le_of_lt grid_pos))
    rw [eq]
    exact le_trans f' (mul_le_mul_of_nonneg_right l (le_of_lt grid_pos))
  · apply square_le (nonneg_intCast_of_nonneg _ hh)
    rw [eq]
    exact le_trans (mul_le_mul_of_nonneg_right r (le_of_lt grid_pos)) c'

theorem Holds.pos (ha : a.Holds x) (ok : a.ok = true) (h : a.val.positive = true) : 0 < x := by
  apply (mul_lt_mul_iff_of_pos_right grid_pos).mp
  rw [Semiring.zero_mul]
  exact (ha ok).pos h

end Fixed
end Bloom.Cert
