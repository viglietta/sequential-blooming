import Blooming.AngularSmallSenseProjection
import Blooming.PanelRead

namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Spatial PhysicalLock
variable {h : Fine c L} {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}
  {mode : Reading.Phase} {q g : ℝ} {w : Bits v}
open Spatial.Panel
variable {a : Fan.Axes} {D : table v} {u : Fin (size v+16) → Time}

theorem mass (h : Fine c L) (v : Fixed) :
    total (List.finRange (size v)) (fun i => ((Forge.row c v i).mass:ℝ)) ≤ travel c v := by
  have p := Forge.output_profile h.pos h.limit v
  have m : Mesh.sumTo (fun i => ((Forge.row c v i).mass:ℝ)) (size v) ≤
      sigma (weightTotal (register v)) (τ c v) :=
    (Mesh.compare p.widths _).trans (Fan.width_total (register v) _).le
  have z := Fan.Gauge.takeSum (fun i => ((Forge.row c v i).mass:ℝ)) _ (le_refl (size v))
  rw [List.take_of_length_le List.length_finRange.le] at z
  apply z.le.trans
  apply m.trans
  unfold sigma travel
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (ranges _).2.1 (rates h.pos v).positive.le

private theorem control {X : Type} (l : List X) {a b m : X → ℝ} {D : ℝ}
    (h : ∀ i, |a i-b i| ≤ m i * D) :
    |total l a - total l b| ≤ total l m * D := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ih,abs_le.mp (h i)]

def Bounded (v : Fixed) (f : Fin (size v) → ℝ) := ∀ i, |f i| ≤ 1

theorem bounded (u : Fin (size v+16) → Time) : Bounded v (remaining (v:=v) u) := by
  intro i
  rw [remaining,abs_le]
  constructor <;> linarith only [(u (hinge i)).property]

theorem affine_bound (h : Fine c L) {f : Fin (size v) → ℝ} (a : Bounded v f)
    {r d r' d' : ℝ} :
    |response c v (panel c v) f r d - response c v (panel c v) f r' d'| ≤
      travel c v * (|r-r'| + |d-d'|) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass h v) (by positivity))
  apply control
  intro i
  have g := Forge.output_profile h.pos h.limit v
  let e := Forge.row c v i
  have m : 0 < (e.mass:ℝ) := g.ordered.mass i
  have j : |(e.slope:ℝ)| ≤ 1 := by
    have s : 16/100 < (e.slope:ℝ) ∧ (e.slope:ℝ) < 17/100 := g.ordered.slope i
    rw [abs_le]
    constructor <;> linarith only [s]
  change |jump e r d * f i - jump e r' d' * f i| ≤ (e.mass:ℝ) * _
  rw [← sub_mul,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (a i)).trans
  have k : jump e r d - jump e r' d' = e.mass * ((d-d') - (r-r')*e.slope) := by
    unfold jump Fan.breakAt
    ring
  rw [k,abs_mul,abs_of_pos m]
  apply mul_le_mul_of_nonneg_left _ m.le
  apply (abs_sub _ _).trans
  rw [abs_mul,add_comm]
  exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) j) _

theorem response_near (h : Fine c L) {f : Fin (size v) → ℝ} (a : Bounded v f)
    {r d r' d' : ℝ} (k : |r-r'| + |d-d'| ≤ L * nu (cap v) (τ c v)) :
    |response c v (panel c v) f r d - response c v (panel c v) f r' d'| ≤ fault c v L := by
  refine (affine_bound h a).trans ((mul_le_mul_of_nonneg_left k (h.travel_pos v).le).trans ?_)
  rw [← mul_assoc,mul_comm _ L]
  exact h.product v

end
end Bloom.Angular.Sense
