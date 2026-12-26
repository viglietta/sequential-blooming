import Blooming.EmitPlaneGenerator

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

theorem listed {n : ℕ} (w : Fin n → ℚ) (k : ℕ) (h : k ≤ n) :
    (((((List.finRange n).take k).map w).sum:ℚ):ℝ) =
      Mesh.sumTo (fun i => (w i:ℝ)) k := by
  induction k with
  | zero => simp [Mesh.sumTo]
  | succ k ih =>
    have j : k < (List.finRange n).length := by simpa using (show k < n from h)
    rw [Mesh.sumTo,dite_eq_left (show k < n from h),List.take_succ_eq_append_getElem j,
      List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,Rat.cast_add,
      ih (Nat.le_of_succ_le h)]
    simp

theorem sum_scale {n : ℕ} (w : Fin n → ℝ) (a : ℝ) (k : ℕ) :
    Mesh.sumTo (fun i => a * w i) k = a * Mesh.sumTo w k := by
  induction k with
  | zero => simp [Mesh.sumTo]
  | succ k ih =>
    rw [Mesh.sumTo,Mesh.sumTo,ih,mul_add]
    split <;> simp

theorem total_eval (c : ℚ) (v : Fixed) (f : Ridge → ℚ) :
    (total c v f:ℝ) = Mesh.sumTo (fun i => (f (row c v i):ℝ)) (size v) := by
  simpa only [total,List.take_of_length_le (List.length_finRange (n:=size v)).le] using
    listed (fun i => f (row c v i)) _ le_rfl

variable {c : ℚ} (pos : 0 < c) (lim : c ≤ 1/4096)
include pos lim

theorem pay (v : Fixed) :
    (step c v:ℝ)^4 * MachineGraph.scaleBudget (register v) ≤ step c v := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  have k : (step c v:ℝ)^3 ≤ step c v := by
    simpa using pow_le_pow_of_le_one h.pos.le (h.tiny.trans h.unit) (by decide : 1 ≤ 3)
  have u := mul_le_mul_of_nonneg_right (h.Bt.trans h.unit) (pow_nonneg h.pos.le 3)
  linarith only [k,u]

theorem total_bound (v : Fixed) (f : Ridge → ℚ) (a : ℝ) (ha : 0 ≤ a)
    (u : ∀ z : Ridge, 0 < (z.mass:ℝ) → 16/100 < (z.slope:ℝ) ∧ (z.slope:ℝ) < 17/100 →
      788 < (z.start:ℝ) ∧ (z.start:ℝ) < 792 →
      0 ≤ (f z:ℝ) ∧ (f z:ℝ) ≤ a*(z.mass:ℝ)) :
    |(total c v f:ℝ)| ≤ a*(step c v:ℝ) := by
  have p := output_profile pos lim v
  have h (i : Fin (size v)) := u (row c v i) (p.ordered.mass i)
    (p.ordered.slope i) (p.ordered.origin i)
  have e : Mesh.sumTo (fun _ : Fin (size v) => (0:ℝ)) (size v) = 0 := by
    simpa only [zero_mul] using sum_scale (fun _ : Fin (size v) => (0:ℝ)) 0 (size v)
  have z := Mesh.compare (v:=fun _ => 0) (w:=fun i => (f (row c v i):ℝ))
    (fun i => (h i).1) (size v)
  rw [e] at z
  rw [total_eval,abs_of_nonneg z]
  refine (Mesh.compare (w:=fun i => a*(row c v i).mass) (fun i => (h i).2) _).trans ?_
  rw [sum_scale]
  apply mul_le_mul_of_nonneg_left _ ha
  have r : Mesh.sumTo (fun i => ((row c v i).mass:ℝ)) (size v) ≤
      Scale.sigma (Scale.weightTotal (register v)) (step c v) :=
    (Mesh.compare p.widths _).trans (width_total (register v) _).le
  apply r.trans
  exact (mul_le_mul_of_nonneg_left (Scale.ranges _).2.1
    (pow_nonneg (Instrument.small pos (lim.trans (by norm_num)) v).pos.le 4)).trans (pay pos lim v)

end
end Bloom.Plan.EmitPlane.Instrument.Forge
