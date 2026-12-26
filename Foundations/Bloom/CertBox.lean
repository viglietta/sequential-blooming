import Std

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

structure Box where
  lo : Int
  hi : Int
  deriving Repr

namespace Box

instance : Add Box := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi⟩⟩
instance : Sub Box := ⟨fun a b => ⟨a.lo - b.hi, a.hi - b.lo⟩⟩
instance : Mul Box := ⟨fun a b =>
  let ll := a.lo * b.lo
  let lh := a.lo * b.hi
  let hl := a.hi * b.lo
  let hh := a.hi * b.hi
  ⟨min (min ll lh) (min hl hh), max (max ll lh) (max hl hh)⟩⟩

def Holds (a : Box) (x : K) : Prop := (a.lo : K) ≤ x ∧ x ≤ (a.hi : K)
def positive (a : Box) : Bool := decide (0 < a.lo)

theorem Holds.pos {a : Box} {x : K} (ha : Holds a x) (h : a.positive = true) : 0 < x :=
  lt_of_lt_of_le (pos_intCast_of_pos _ (of_decide_eq_true h)) ha.1

theorem Holds.add {a b : Box} {x y : K} (ha : Holds a x) (hb : Holds b y) :
    Holds (a + b) (x + y) := by
  change ((a.lo + b.lo : Int) : K) ≤ x+y ∧ x+y ≤ ((a.hi+b.hi : Int) : K)
  rw [Ring.intCast_add, Ring.intCast_add]
  unfold Holds at *
  grind

theorem Holds.sub {a b : Box} {x y : K} (ha : Holds a x) (hb : Holds b y) :
    Holds (a - b) (x - y) := by
  change ((a.lo - b.hi : Int) : K) ≤ x-y ∧ x-y ≤ ((a.hi-b.lo : Int) : K)
  rw [Ring.intCast_sub, Ring.intCast_sub]
  unfold Holds at *
  grind

theorem corner {l u a b c d x y : K} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (ll : l ≤ a*c ∧ a*c ≤ u) (lh : l ≤ a*d ∧ a*d ≤ u)
    (hl : l ≤ b*c ∧ b*c ≤ u) (hh : l ≤ b*d ∧ b*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  have edge (p : K) (hp : l ≤ p*c ∧ p*c ≤ u) (hq : l ≤ p*d ∧ p*d ≤ u) :
      l ≤ p*y ∧ p*y ≤ u := by
    rcases le_total (a := 0) (b := p) with h | h
    · exact ⟨le_trans hp.1 (mul_le_mul_of_nonneg_left hy.1 h),
        le_trans (mul_le_mul_of_nonneg_left hy.2 h) hq.2⟩
    · exact ⟨le_trans hq.1 (mul_le_mul_of_nonpos_left hy.2 h),
        le_trans (mul_le_mul_of_nonpos_left hy.1 h) hp.2⟩
  have ha := edge a ll lh
  have hb := edge b hl hh
  rcases le_total (a := 0) (b := y) with h | h
  · exact ⟨le_trans ha.1 (mul_le_mul_of_nonneg_right hx.1 h),
      le_trans (mul_le_mul_of_nonneg_right hx.2 h) hb.2⟩
  · exact ⟨le_trans hb.1 (mul_le_mul_of_nonpos_right hx.2 h),
      le_trans (mul_le_mul_of_nonpos_right hx.1 h) ha.2⟩

theorem cast_le {a b : Int} (h : a ≤ b) : (a : K) ≤ (b : K) := by
  apply OrderedAdd.sub_nonneg_iff.mp
  rw [← Ring.intCast_sub]
  exact nonneg_intCast_of_nonneg _ (by omega)

theorem Holds.mul {a b : Box} {x y : K} (ha : Holds a x) (hb : Holds b y) :
    Holds (a * b) (x * y) := by
  apply corner ha hb
  all_goals
    rw [← Ring.intCast_mul]
    constructor <;> apply cast_le <;>
      simp only [HMul.hMul, Mul.mul] <;> omega

end Box
end Bloom.Cert
