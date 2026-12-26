import Blooming.EmitPlaneDomain

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

variable {I : Type} {w : I → Word} {a b : I → ℚ} {p : I → ℕ}

theorem below (s : Q w a) (t : Q w b) : Bit w (fun x => decide (a x < b x)) := by
  have z := (s.sub t).call firstWord_polyTime
  simp only [ratWord,SectionE.SignedRationalNormalization.encode,firstWord_pair] at z
  exact z.change fun x => by simp [Rat.num_neg,sub_neg]

theorem small_value (s : Q w a) (t : Q w b) : Q w (fun x => min (a x) (b x)) := by
  apply Fast.change (Instrument.select (below s t) s t)
  intro x
  dsimp only
  by_cases h : a x < b x
  · simp [h,min_eq_left h.le]
  simp [h,min_eq_right (le_of_not_gt h)]

theorem large_value (s : Q w a) (t : Q w b) : Q w (fun x => max (a x) (b x)) := by
  apply Fast.change (Instrument.select (below s t) t s)
  intro x
  dsimp only
  by_cases h : a x < b x
  · simp [h,max_eq_right h.le]
  simp [h,max_eq_left (le_of_not_gt h)]

def clamp (k : Box) (v : ℚ) :=
  max ((k.lo:ℚ)/grid) (min ((k.hi:ℚ)/grid) v)

theorem clamp_fast (k : Box) (s : Q w a) : Q w (fun x => clamp k (a x)) :=
  large_value (Q.const _) (small_value (Q.const _) s)

theorem clamp_ok {k : Box} {v : ℝ} (q : ℚ) (h : k.Holds (v * (grid:ℝ))) :
    k.Holds ((clamp k q:ℝ) * grid) ∧ |(clamp k q:ℝ)-v| ≤ |(q:ℝ)-v| := by
  have l := (div_le_iff₀ scale_pos).mpr h.1
  have u := (le_div_iff₀ scale_pos).mpr h.2
  have p := abs_nonneg ((q:ℝ)-v)
  have r := le_abs_self ((q:ℝ)-v)
  have s := neg_le_abs ((q:ℝ)-v)
  simp only [clamp,Box.Holds,Rat.cast_max,Rat.cast_min,Rat.cast_div,Rat.cast_intCast,
    ← div_le_iff₀ scale_pos,← le_div_iff₀ scale_pos,abs_le]
  constructor
  · exact ⟨le_max_left ..,max_le (l.trans u) (min_le_left ..)⟩
  rw [le_sub_iff_add_le,sub_le_iff_le_add]
  exact ⟨le_max_of_le_right (le_min (by linarith only [u,p]) (by linarith only [s])),
    max_le (by linarith only [l,p]) (min_le_of_right_le (by linarith only [r]))⟩

def triangle (m : ℕ) : Instrument.Probe := fun i =>
  clamp (Axes.near i) (measured (probe_valid i) m)

theorem triangle_time (t : Len w p) (i : Axes.Slot) : Q w (fun x => triangle (p x) i) :=
  clamp_fast _ (measured_fast (probe_valid i) t)

theorem triangle_ok (m : ℕ) : Instrument.Triangle (triangle m) :=
  fun i _ => (clamp_ok _ (Axes.probes_fit at_root.1 i)).1

theorem triangle_error (m : ℕ) (i : Axes.Slot) :
    |(triangle m i:ℝ)-Expr.eval realRoot truth (Axes.probes i)| ≤ dyadic m :=
  (clamp_ok _ (Axes.probes_fit at_root.1 i)).2.trans (measured_error (probe_valid i) _)

end
end Bloom.Plan.EmitPlane.Reference
