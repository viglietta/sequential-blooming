import Blooming.AngularSmallSensePatch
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

def sizeError (c : ℚ) (v : Fixed) (L : ℝ) := 10000*L*kappa (τ c v)

theorem Fine.unit (h : Fine c L) (v : Fixed) :
    travel c v ≤ kappa (τ c v) ∧ kappa (τ c v) ≤ L*kappa (τ c v) ∧
    eps (τ c v) ≤ travel c v ∧ 0 < kappa (τ c v) := by
  have p : 0 < kappa (τ c v) := pow_pos (h.tiny v).pos 3
  exact ⟨(le_mul_of_one_le_left (h.travel_pos v).le h.large).trans (h.coarse v),
    le_mul_of_one_le_left p.le h.large,
    le_mul_of_one_le_left (rates h.pos v).positive.le (h.tiny v).big,p⟩

theorem sides (h : Fine c L) (v : Fixed) (w : Bits v) :
    |floorL c v (panel c v) w| ≤ travel c v ∧ |floorR c v (panel c v) w| ≤ travel c v := by
  have b := (graph v).bounds
  have m := readings (register v) w b
  have j := threshold_range (register v) b
  have u : 0 < eps (τ c v) := (rates h.pos v).positive
  have t : Triangle (panel c v) := Reference.triangle_ok _
  rw [floorL,floorR,ordinary_left _ _ t w,ordinary_right _ _ t w,abs_mul,abs_mul,
    abs_of_pos u,travel,mul_comm (cap v)]
  constructor <;> apply mul_le_mul_of_nonneg_left _ u.le
  · simp only [Reading.ideal,Reading.fraction,Reading.lo]
    push_cast
    unfold cap
    rw [sub_div]
    exact (abs_sub _ _).trans (by linarith only [m.1,j.1,abs_nonneg ((Lm (register v):ℝ)/8)])
  simp only [Reading.ideal,Reading.fraction]
  push_cast
  exact m.2.2.trans (div_le_self (h.tiny v).budget.le (by norm_num))

theorem safe_lower {s : Fin n → Time} {r : Ray d s} (a : Patch L r) (j : Interior L r)
    (h : Fine c L) (v : Fixed) {y : ℝ} (e : r.q r.x = y)
    (b : -y ≤ sizeError c v L) : Lower d s y := by
  rw [← e]
  exact a.lower h v (by rw [e];exact b) j

theorem shifted_bound {a b D : ℝ} (h : Fine c L) (v : Fixed) (w : Bits v)
    (r : |D - floorL c v (panel c v) w| ≤ fault c v L) (j : shifted c v L mode a b) :
    -(D-drop a b) ≤ sizeError c v L := by
  have y := abs_le.mp ((sides h v w).1)
  have e := h.unit v
  unfold sizeError
  unfold shifted at j
  split at j
  · have g := abs_le.mp (entry_drop h v j.1 j.2)
    have q : eps (τ c v) * leftDrop (register v) ≤ travel c v :=
      (mul_le_mul_of_nonneg_left (drop_range _).2 (rates h.pos v).positive.le).trans
        (mul_comm _ _).le
    linarith only [y,g,q,e,abs_le.mp r,h.tight v]
  obtain ⟨rfl,rfl⟩ := j
  rw [show drop 0 0 = 0 by simp [drop]]
  linarith only [y,e,abs_le.mp r,h.tight v]

theorem right_bound {D : ℝ} (h : Fine c L) (v : Fixed) (w : Bits v)
    (r : |D - floorR c v (panel c v) w| ≤ fault c v L) :
    -D ≤ sizeError c v L := by
  unfold sizeError
  linarith only [abs_le.mp ((sides h v w).2),h.unit v,abs_le.mp r,h.tight v]

theorem closed_bound {D R : ℝ} (h : Fine c L) (v : Fixed) (w : Bits v) (e : R ≤ 5000)
    (r : |D - (floorL c v (panel c v) w - kappa (τ c v) * (R-830))| ≤ fault c v L) :
    -D ≤ sizeError c v L := by
  unfold sizeError
  linarith only [abs_le.mp ((sides h v w).1),h.unit v,abs_le.mp r,h.tight v,
    mul_le_mul_of_nonneg_left e (h.unit v).2.2.2.le]

end
end Bloom.Angular.Sense
