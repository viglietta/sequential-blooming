import Blooming.FlatMinimum
import Blooming.IntegerBranch

namespace Bloom.Plan.IntegerHull
open Pattern Target Spatial

def v (x : Quad) := real (normal x)
def atQ (x : Quad) := real (point x)
theorem inner (x y : Quad) : Spatial.dot (v x) (v y) = (lhs x y:ℝ) := by
  rw [v,v,← Raw.cast_dot,qq]
  simp

theorem evaluate (x y : Quad) :
    Spatial.dot (v x) (atQ y) = (lhs x y:ℝ) / y.w := by
  rw [v,atQ,← Raw.cast_dot,dot]
  simp

def weight (x p : Quad) := (x.w:ℝ)*p.w
def diff (u x p : Quad) := lhs u x * p.w - lhs u p * x.w
def deficit (b x p : Quad) := (b.w*x.w-lhs b x)*p.w

theorem diff_eq (u : Quad) {x p : Quad} (xp : 0 < x.w) (pp : 0 < p.w) :
    (diff u x p:ℝ) = weight x p * Spatial.dot (v u) (atQ x - atQ p) := by
  rw [dot_minus,evaluate,evaluate]
  simp only [diff,Int.cast_sub,Int.cast_mul,weight]
  have h : (x.w:ℝ) ≠ 0 := by exact_mod_cast xp.ne'
  have k : (p.w:ℝ) ≠ 0 := by exact_mod_cast pp.ne'
  field_simp

theorem deficit_eq (b p : Quad) {x : Quad} (xp : 0 < x.w) :
    (deficit b x p:ℝ) = weight x p * ((b.w:ℝ) - Spatial.dot (v b) (atQ x)) := by
  rw [evaluate]
  simp only [deficit,Int.cast_sub,Int.cast_mul,weight]
  have h : (x.w:ℝ) ≠ 0 := by exact_mod_cast xp.ne'
  field_simp

def term (b u p : Quad) (μ : ℤ) (x a : Quad) :=
  (diff u x p - μ*deficit b x p)*lhs a b + deficit b x p*lhs u a

theorem term_eq (b u : Quad) (μ : ℤ) (a : Quad) {x p : Quad}
    (xp : 0 < x.w) (pp : 0 < p.w) :
    (term b u p μ x a:ℝ) =
      weight x p * part (v b) (v u) (atQ p) b.w μ (atQ x) (v a) := by
  simp only [term,Int.cast_add,Int.cast_mul,Int.cast_sub,diff_eq u xp pp,deficit_eq b p xp,
    part,inner]
  ring

def pairTest (strict : Bool) (X Y A B : ℤ) :=
  if strict then decide (0 < X ∧ 0 < Y)
  else decide (0 ≤ X ∧ (0 ≤ Y ∨ A*Y^2 ≤ B*X^2))

theorem pair_ok {a b : Quad} {X Y : ℤ} {strict : Bool}
    (ha : 0 < Spatial.sq (v a)) (hb : 0 < Spatial.sq (v b))
    (test : pairTest strict X Y (lhs a a) (lhs b b) = true) :
    pass strict (mag (v b)*X + mag (v a)*Y) := by
  have ap := mag_pos ha
  have bp := mag_pos hb
  cases strict
  · have e : 0 ≤ X ∧ (0 ≤ Y ∨ lhs a a*Y^2 ≤ lhs b b*X^2) := of_decide_eq_true test
    have x : (0:ℝ) ≤ X := by exact_mod_cast e.1
    refine ⟨?_,by simp⟩
    rcases e.2 with y|g
    · have yp : (0:ℝ) ≤ Y := by exact_mod_cast y
      positivity
    have z : (mag (v a)*Y)^2 ≤ (mag (v b)*X)^2 := by
      rw [mul_pow,mul_pow,mag_sq,mag_sq,Spatial.sq,Spatial.sq,inner,inner]
      exact_mod_cast g
    nlinarith only [z,mul_nonneg bp.le x]
  · have e : 0 < X ∧ 0 < Y := of_decide_eq_true test
    have x : (0:ℝ) < X := by exact_mod_cast e.1
    have y : (0:ℝ) < Y := by exact_mod_cast e.2
    have pos := add_pos (mul_pos bp x) (mul_pos ap y)
    exact ⟨pos.le,fun _ => pos⟩

def flatTest (strict : Bool) (a b u p : Quad) (μ : ℤ) (x : Quad) :=
  pairTest strict (term b u p μ x a) (term b u p μ x b) (lhs a a) (lhs b b)

theorem flatTest_ok {a b u x p : Quad} {μ : ℤ} {strict : Bool}
    (ha : 0 < Spatial.sq (v a)) (hb : 0 < Spatial.sq (v b))
    (xp : 0 < x.w) (pp : 0 < p.w)
    (test : flatTest strict a b u p μ x = true) :
    pass strict (score (v a) (v b) (v u) (atQ p) b.w μ (atQ x)) := by
  have e := pair_ok ha hb test
  rw [term_eq _ _ _ _ xp pp,term_eq _ _ _ _ xp pp] at e
  have positive : 0 < weight x p := by unfold weight; positivity
  apply (pass.scale positive).mp
  unfold score
  convert e using 1
  ring

end Bloom.Plan.IntegerHull
