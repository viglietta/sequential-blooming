import Bloom.CertVector

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Arc
open V

def k (w : V K) := dot w w
def den (w : V K) (s t : K) := 1+s*t*k w

def turn (o w p : V K) (s : K) :=
  let z := scale s w
  let v := p-o
  p + scale (2/(1+dot z z)) (cross z (v + cross z v))

def control (o w p : V K) (s t : K) :=
  let a := turn o w p s
  a + scale ((t-s)/den w s t) (cross w (a-o))

theorem sq (z : K) : 0 ≤ z*z := by
  have := sq_nonneg (a:=z)
  grind

theorem k_nonneg (w : V K) : 0 ≤ k w := by
  have hx := sq w.x
  have hy := sq w.y
  have hz := sq w.z
  simp only [k,dot]
  grind

theorem den_pos (w : V K) {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 < den w s t := by
  have := mul_nonneg (mul_nonneg hs ht) (k_nonneg w)
  unfold den
  grind

theorem diag (w : V K) (s : K) : 0 < den w s s := by
  have := mul_nonneg (sq s) (k_nonneg w)
  unfold den
  grind

private theorem cancel {a b c : K} (p : 0 < a) (h : a*b = a*c) : b = c := by
  have he := Field.inv_mul_cancel (a:=a) (by grind)
  calc
    b = (a⁻¹*a)*b := by rw [he,Semiring.one_mul]
    _ = (a⁻¹*a)*c := by rw [Semiring.mul_assoc,h,← Semiring.mul_assoc]
    _ = c := by rw [he,Semiring.one_mul]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem third (w v : V K) : cross w (cross w (cross w v)) = scale (-(k w)) (cross w v) := by
  simp only [k, dot, cross, scale, V.mk.injEq]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem den_eq (w : V K) (s : K) : 1 + dot (scale s w) (scale s w) = den w s s := by
  simp only [k, dot, den, scale]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem first (w v : V K) (s : K) :
    cross (scale s w) (v + cross (scale s w) v) =
      scale s (cross w v) + scale (s*s) (cross w (cross w v)) := by
  simp only [cross, scale, add_eq, V.mk.injEq]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem add_scale (n p u v : V K) (a b c : K) :
    dot n (p + scale a (scale b u + scale c v)) =
      dot n p + a * (b * dot n u + c * dot n v) := by
  simp only [dot, scale, add_eq]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem cross_sum (w o p u v : V K) (a b c : K) :
    cross w (p + scale a (scale b u + scale c v) - o) =
      cross w (p-o) + scale a (scale b (cross w u) + scale c (cross w v)) := by
  simp only [cross, scale, add_eq, sub_eq, V.mk.injEq]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem project_scale (n u : V K) (a : K) : dot n (scale a u) = a*dot n u := by
  simp only [dot,scale]
  grind

theorem first_eq (n o w p : V K) (s : K) :
    den w s s * dot n (turn o w p s) =
      den w s s * dot n p + 2*s*dot n (cross w (p-o)) +
      2*s*s*dot n (cross w (cross w (p-o))) := by
  have hp := diag w s
  have e := Field.mul_inv_cancel (a:=den w s s) (by grind)
  unfold turn
  dsimp only
  rw [den_eq,first,add_scale,Field.div_eq_mul_inv]
  grind

theorem second_eq (n o w p : V K) (s : K) :
    den w s s * dot n (cross w (turn o w p s - o)) =
      (1-s*s*k w)*dot n (cross w (p-o)) + 2*s*dot n (cross w (cross w (p-o))) := by
  have hp := diag w s
  have e := Field.mul_inv_cancel (a:=den w s s) (by grind)
  unfold turn
  dsimp only
  rw [den_eq,first,cross_sum,third,add_scale,project_scale,Field.div_eq_mul_inv]
  unfold den at *
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem add_one (n p u : V K) (a : K) : dot n (p + scale a u) = dot n p + a * dot n u := by
  simp only [dot, scale, add_eq]
  grind

theorem middle_eq (n o w p : V K) {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    den w s t * dot n (control o w p s t) =
      den w s t * dot n p + (s+t)*dot n (cross w (p-o)) +
      2*s*t*dot n (cross w (cross w (p-o))) := by
  have hp := den_pos w hs ht
  have e := Field.mul_inv_cancel (a:=den w s t) (by grind)
  have mid : den w s t * dot n (control o w p s t) =
      den w s t * dot n (turn o w p s) + (t-s)*dot n (cross w (turn o w p s - o)) := by
    unfold control
    dsimp only
    rw [add_one, Field.div_eq_mul_inv]
    grind
  rw [mid]
  apply cancel (diag w s)
  rw [Semiring.left_distrib,
    show den w s s * (den w s t * dot n (turn o w p s)) =
      den w s t * (den w s s * dot n (turn o w p s)) from by grind,
    show den w s s * ((t-s)*dot n (cross w (turn o w p s - o))) =
      (t-s)*(den w s s * dot n (cross w (turn o w p s - o))) from by grind,
    first_eq,second_eq]
  unfold den
  grind

def left (w : V K) (s z t : K) := (t-z)*(t-z)*den w s s
def middle (w : V K) (s z t : K) := 2*(t-z)*(z-s)*den w s t
def right (w : V K) (s z t : K) := (z-s)*(z-s)*den w t t
def total (w : V K) (s z t : K) := (t-s)*(t-s)*den w z z

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem add_total (w : V K) (s z t : K) :
    left w s z t + middle w s z t + right w s z t = total w s z t := by
  unfold left middle right total den
  grind

theorem identity (n o w p : V K) {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : K) :
    total w s z t * dot n (turn o w p z) =
      left w s z t * dot n (turn o w p s) +
      middle w s z t * dot n (control o w p s t) +
      right w s z t * dot n (turn o w p t) := by
  unfold total left middle right
  rw [Semiring.mul_assoc _ (den w z z), Semiring.mul_assoc _ (den w s s),
      Semiring.mul_assoc _ (den w s t), Semiring.mul_assoc _ (den w t t),
      first_eq, first_eq, middle_eq n o w p hs ht, first_eq]
  unfold den
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem linear (n u v : V K) : dot n (u+v) = dot n u + dot n v := by
  simp only [dot,add_eq]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem dot_ext {u v : V K} (h : ∀ n, dot n u = dot n v) : u = v := by
  have h1 := h ⟨1,0,0⟩
  have h2 := h ⟨0,1,0⟩
  have h3 := h ⟨0,0,1⟩
  cases u
  cases v
  simp only [dot,V.mk.injEq] at *
  grind

theorem triangle (o w p : V K) {s z t : K} (hs : 0 ≤ s)
    (hst : s < t) (h1 : s ≤ z) (h2 : z ≤ t) :
    ∃ a b c : K, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ (s < z → 0 < c) ∧ a+b+c = 1 ∧
    turn o w p z = scale a (turn o w p s) + scale b (control o w p s t) +
      scale c (turn o w p t) := by
  have ht := le_trans hs (le_of_lt hst)
  have ts := OrderedAdd.sub_pos_iff.mpr hst
  have tz := OrderedAdd.sub_nonneg_iff.mpr h2
  have zs := OrderedAdd.sub_nonneg_iff.mpr h1
  have hT : 0 < total w s z t := mul_pos (mul_pos ts ts) (diag w z)
  have ip := inv_pos_iff.mpr hT
  have lt := le_of_lt ip
  have la := mul_nonneg (sq (t-z)) (le_of_lt (diag w s))
  have lb := mul_nonneg (mul_nonneg (mul_nonneg (show (0:K) ≤ 2 from by grind) tz) zs)
    (le_of_lt (den_pos w hs ht))
  have lc := mul_nonneg (sq (z-s)) (le_of_lt (diag w t))
  have inv := Field.mul_inv_cancel (a:=total w s z t) (by grind)
  refine ⟨left w s z t * (total w s z t)⁻¹,middle w s z t * (total w s z t)⁻¹,
    right w s z t * (total w s z t)⁻¹,mul_nonneg la lt,mul_nonneg lb lt,mul_nonneg lc lt,?_,?_,?_⟩
  · intro hz
    have p := OrderedAdd.sub_pos_iff.mpr hz
    exact mul_pos (mul_pos (mul_pos p p) (diag w t)) ip
  · rw [← Semiring.right_distrib,← Semiring.right_distrib,add_total,inv]
  · apply dot_ext
    intro n
    rw [linear,linear,project_scale,project_scale,project_scale]
    apply cancel hT
    rw [identity n o w p hs ht z]
    grind

end Arc
end Bloom.Cert
