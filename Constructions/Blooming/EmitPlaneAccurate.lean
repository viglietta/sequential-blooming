import Blooming.AngularSmallRoot
import Blooming.Inexact

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

variable {I : Type} {u v : I → ℝ} {s t : ℕ → I → ℚ}

def Accurate (u : I → ℝ) (s : ℕ → I → ℚ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ m ≥ d, ∀ i,
    |u i| ≤ C ∧ |(s m i:ℝ)-u i| ≤ C*dyadic m

theorem eventually_small {e : ℝ} (a : 0 < e) : ∃ d : ℕ, ∀ m ≥ d, dyadic m ≤ e := by
  obtain ⟨d,h⟩ := Scale.arbitrarily_small a
  exact ⟨d,fun m t => le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) t)) h.le⟩

namespace Accurate

theorem exact_value {f : I → ℚ} {a : ℝ} (p : 1 ≤ a) (h : ∀ i, |(f i:ℝ)| ≤ a) :
    Accurate (fun i => (f i:ℝ)) (fun _ => f) :=
  ⟨a,p,0,fun m _ i => ⟨h i,by simpa using mul_nonneg (zero_le_one.trans p) (dyadic_pos m).le⟩⟩

theorem neg (a : Accurate u s) :
    Accurate (fun i => -u i) (fun m i => -s m i) := by
  obtain ⟨C,p,d,f⟩ := a
  refine ⟨C,p,d,fun m h i => ?_⟩
  simpa only [Rat.cast_neg,abs_neg,neg_sub_neg,abs_sub_comm] using f m h i

theorem add (a : Accurate u s) (b : Accurate v t) :
    Accurate (fun i => u i + v i) (fun m i => s m i + t m i) := by
  obtain ⟨C,p,d,f⟩ := a
  obtain ⟨D,q,e,g⟩ := b
  refine ⟨C+D,by linarith,max d e,fun m h i => ?_⟩
  obtain ⟨l,r⟩ := f m ((le_max_left ..).trans h) i
  obtain ⟨z,w⟩ := g m ((le_max_right ..).trans h) i
  refine ⟨(abs_add_le _ _).trans (add_le_add l z),?_⟩
  rw [Rat.cast_add,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add r w)

theorem sub (a : Accurate u s) (b : Accurate v t) :
    Accurate (fun i => u i - v i) (fun m i => s m i - t m i) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem mul (a : Accurate u s) (b : Accurate v t) :
    Accurate (fun i => u i * v i) (fun m i => s m i * t m i) := by
  obtain ⟨C,p,d,f⟩ := a
  obtain ⟨D,q,e,g⟩ := b
  have c : 0 < C := zero_lt_one.trans_le p
  have k : 0 < D := zero_lt_one.trans_le q
  have w : 1 ≤ C*D := one_le_mul_of_one_le_of_one_le p q
  refine ⟨3*(C*D),by linarith,max d e,fun m h i => ?_⟩
  obtain ⟨l,r⟩ := f m ((le_max_left ..).trans h) i
  obtain ⟨z,o⟩ := g m ((le_max_right ..).trans h) i
  have bnd : |(t m i:ℝ)| ≤ 2*D := by
    linarith only [o,z,abs_sub_abs_le_abs_sub (t m i:ℝ) (v i),
      mul_le_of_le_one_right k.le (dyadic_le m)]
  constructor
  · rw [abs_mul]
    exact (mul_le_mul l z (abs_nonneg _) c.le).trans (by linarith)
  rw [Rat.cast_mul,show (s m i:ℝ)*t m i-u i*v i =
    ((s m i:ℝ)-u i)*t m i+u i*((t m i:ℝ)-v i) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have r' := mul_le_mul r bnd (abs_nonneg _) (mul_nonneg c.le (dyadic_pos m).le)
  have o' := mul_le_mul l o (abs_nonneg _) c.le
  linarith only [r',o']

private theorem nonzero {a : ℝ} (_h : 0 < a) {x y : ℝ}
    (u : a ≤ |x|) (v : |y-x| ≤ a/2) : a/2 ≤ |y| := by
  linarith only [u,v,abs_sub_abs_le_abs_sub x y,abs_sub_comm y x]

theorem inv (b : Accurate u s) {a : ℝ} (ha : 0 < a) (lo : ∀ i, a ≤ |u i|) :
    Accurate (fun i => (u i)⁻¹) (fun m i => (s m i)⁻¹) := by
  obtain ⟨C,p,d,f⟩ := b
  have k : 0 < C := zero_lt_one.trans_le p
  obtain ⟨e,h⟩ := eventually_small (show 0 < a/2/C by positivity)
  refine ⟨max 1 (max (a⁻¹) (C/(a/2*a))),le_max_left ..,max d e,fun m hm i => ?_⟩
  have y := (f m ((le_max_left ..).trans hm) i).2
  have r := (le_div_iff₀ k).mp (h m ((le_max_right ..).trans hm))
  rw [mul_comm] at r
  have q := nonzero ha (lo i) (y.trans r)
  have u₀ := abs_pos.mp (ha.trans_le (lo i))
  have v₀ := abs_pos.mp ((half_pos ha).trans_le q)
  constructor
  · rw [abs_inv]
    have t : |u i|⁻¹ ≤ a⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ha (lo i)
    exact t.trans ((le_max_left ..).trans (le_max_right ..))
  rw [Rat.cast_inv,show (s m i:ℝ)⁻¹ - (u i)⁻¹ =
    (u i-(s m i:ℝ))/((s m i:ℝ)*u i) by field_simp,abs_div,abs_mul,abs_sub_comm]
  have e' := div_le_div₀ (mul_nonneg k.le (dyadic_pos m).le) y
    (show 0 < a/2*a by positivity) (mul_le_mul q (lo i) ha.le (abs_nonneg _))
  rw [show C*dyadic m/(a/2*a) = C/(a/2*a)*dyadic m by ring] at e'
  exact e'.trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..)) (dyadic_pos m).le)

theorem div (b : Accurate u s) (z : Accurate v t) {a : ℝ}
    (ha : 0 < a) (lo : ∀ i, a ≤ |v i|) :
    Accurate (fun i => u i / v i) (fun m i => s m i / t m i) := by
  simpa only [div_eq_mul_inv] using b.mul (z.inv ha lo)

theorem sqrt (b : Accurate u s) {a : ℝ} (ha : 0 < a) (lo : ∀ i, a ≤ u i) :
    Accurate (fun i => Real.sqrt (u i)) (fun m i => floorSqrt (s m i) m) := by
  obtain ⟨C,p,d,f⟩ := b
  have k : 0 < C := zero_lt_one.trans_le p
  obtain ⟨e,h⟩ := eventually_small (show 0 < a/2/C by positivity)
  refine ⟨max C (1+C/Real.sqrt a),p.trans (le_max_left ..),max d e,fun m hm i => ?_⟩
  obtain ⟨z,y⟩ := f m ((le_max_left ..).trans hm) i
  have r := (le_div_iff₀ k).mp (h m ((le_max_right ..).trans hm))
  have u₀ := ha.trans_le (lo i)
  have v₀ : 0 ≤ (s m i : ℝ) := by linarith only [lo i,(abs_le.mp y).1,r,ha]
  constructor
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply le_trans _ (le_max_left ..)
    nlinarith only [Real.sq_sqrt u₀.le,p,le_abs_self (u i),z]
  have l : Real.sqrt a ≤ Real.sqrt (s m i) + Real.sqrt (u i) :=
    (Real.sqrt_le_sqrt (lo i)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have eq : |Real.sqrt (s m i)-Real.sqrt (u i)| * Real.sqrt a ≤ C*dyadic m := by
    apply (mul_le_mul_of_nonneg_left l (abs_nonneg _)).trans
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (s m i)+Real.sqrt (u i) by positivity),← abs_mul,
      mul_comm,← sq_sub_sq,Real.sq_sqrt v₀,Real.sq_sqrt u₀.le]
    exact y
  have g := (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mpr eq
  obtain ⟨_,q,z⟩ := root_error _ m v₀
  have t : |(floorSqrt (s m i) m:ℝ)-Real.sqrt (s m i)| ≤ dyadic m := by
    rw [abs_of_nonpos (sub_nonpos.mpr q)]
    linarith only [z]
  apply (abs_sub_le _ (Real.sqrt (s m i)) _).trans
  apply (add_le_add t g).trans
  rw [show dyadic m+C*dyadic m/Real.sqrt a = (1+C/Real.sqrt a)*dyadic m by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (dyadic_pos m).le

end Accurate

end
end Bloom.Plan.EmitPlane.Reference
