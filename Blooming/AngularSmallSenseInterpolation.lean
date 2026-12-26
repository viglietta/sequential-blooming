import Blooming.AngularSmallSenseStates
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

variable {v : Compact.Emit.Fixed} {r : stages v} {i : Fin (size v + 16)}
open Set

def phase (t : ℝ) : Time :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem phase_cont : Continuous fun t => (phase t).val :=
  continuous_const.max (continuous_const.min continuous_id)

theorem phase_val {t : ℝ} (e : t ∈ Icc (0:ℝ) 1) : (phase t).val = t := by
  simp [phase,min_eq_right e.2,max_eq_right e.1]

@[simp] theorem phase_start : phase 0 = time.start :=
  Subtype.ext (phase_val ⟨le_refl _,zero_le_one⟩)

@[simp] theorem phase_end : phase 1 = time.finish :=
  Subtype.ext (phase_val ⟨zero_le_one,le_refl _⟩)

theorem at_phase (r : stages v) (i : Fin (size v+16)) (t : Time) (j : Fin (size v+16)) :
    (time.sweep r i t j).val =
      (1-t.val) * (time.rest r j).val + t.val * (time.rest (Bloom.toggle r i) j).val := by
  by_cases e : j = i
  · subst j
    cases h : r i <;> simp [Clock.sweep,Clock.rest,Bloom.toggle,h,time]
  simp only [Clock.sweep,Bloom.toggle,Clock.rest,ite_eq_right e]
  ring

theorem at_data (r : stages v) (i : Fin (size v+16)) (t : Time) (j : Fin (size v)) :
    remaining (v:=v) (time.sweep r i t) j =
      (1-t.val) * fractions v (Angular.Sense.code v r) j +
      t.val * fractions v (Angular.Sense.code v (Bloom.toggle r i)) j := by
  rw [←data_rest,←data_rest]
  unfold remaining
  rw [at_phase (v:=v)]
  ring

theorem at_response (r : stages v) (i : Fin (size v+16)) (t : Time)
    (z : ℚ) (p : Instrument.Probe) :
    up z v p (remaining (v:=v) (time.sweep r i t)) =
      (1-t.val) * up z v p (fractions v (Angular.Sense.code v r)) +
      t.val * up z v p (fractions v (Angular.Sense.code v (Bloom.toggle r i))) := by
  unfold Angular.Sense.up response
  rw [← total_mul,← total_mul,← total_add]
  apply total_congr
  intro j
  rw [at_data]
  ring

private theorem convex_bound {r a b c p q w t v u e : ℝ}
    (k : 4.74 ≤ r) (s : 0 ≤ t) (l : t ≤ 1) (m : 0 < v) (j : e ≤ v)
    (z : |r*c - u| ≤ e) (x : |r*a - p| ≤ e) (y : |r*b - q| ≤ e)
    (aa : |a| ≤ v) (bb : |b| ≤ v) (d : u = (1-t)*p + t*q) (bnd : 2*v ≤ w) :
    -c ≤ w := by
  have h : 0 < r := by linarith only [k]
  have i : -r*v - e ≤ p := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp aa).1 h.le,abs_le.mp x]
  have o : -r*v - e ≤ q := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp bb).1 h.le,abs_le.mp y]
  apply le_trans _ bnd
  apply le_of_mul_le_mul_left _ h
  linarith only [d,abs_le.mp z,mul_le_mul_of_nonneg_left i (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left o s,mul_le_mul_of_nonneg_right k m.le,j,m]

theorem at_safe {q g q₀ g₀ q₁ g₁ : ℝ} (f : Angular.Sense.Fine z (allowance z))
    (r : stages v) (i : Fin (size v+16)) (t : Time)
    (a : TipData f v (Angular.Sense.panel z v) (fractions v (Angular.Sense.code v r)) q₀ g₀)
    (b : TipData f v (Angular.Sense.panel z v) (fractions v (Angular.Sense.code v (Bloom.toggle r i))) q₁ g₁)
    (k : TipData f v (Angular.Sense.panel z v)
      (remaining (v:=v) (time.sweep r i t)) q g) :
    -q ≤ sizeError z v (allowance z) := by
  have h : Triangle (Angular.Sense.panel z v) := Reference.triangle_ok _
  have l : |q₀| ≤ travel z v := q_bound (graph v).bounds (a.decoded h)
  have u : |q₁| ≤ travel z v := q_bound (graph v).bounds (b.decoded h)
  refine convex_bound (rates f.pos v).c_lo t.property.1 t.property.2 (f.travel_pos v)
    ?_ k.lateral a.lateral b.lateral l u ?_ ?_
  · linarith only [f.tight v,(f.unit v).2.2.1,f.travel_pos v]
  · rw [at_response (v:=v)]
    ring
  unfold sizeError
  linarith only [f.unit v]

end
end Bloom.Plan.MeshCert.Accuracy
