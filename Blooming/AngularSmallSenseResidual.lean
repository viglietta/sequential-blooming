import Blooming.AngularSmallSenseTrial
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

namespace Trial
open Cert.Ref (Param Pt X)
open Cert.Ref.Panel (pt eval dot_eval)
open Plan.EmitPlane.Correct (value Settings Ex)
open Cert.Ref.Tangent (Point)

def base (c : ℚ) (v : Fixed) := Reference.cast (Forge.agent c v)
def tip (c : ℚ) (v : Fixed) := predicted (Forge.command c v) (base c v)
def anchor (c : ℚ) (v : Fixed) := pointA (Forge.command c v) (base c v)

theorem residual (h : Fine c L) (lim : c ≤ Forge.limit) (v : Fixed) :
    |sensor (base c v) (tip c v) - Forge.qStar c v| ≤ fault c v L / 100 ∧
    |edge (base c v) (tip c v) - Forge.gStar c v| ≤ fault c v L / 100 ∧
    |derivative (base c v) (anchor c v) - Forge.velocity c v| ≤ travel c v / 100 := by
  have k := (h.tiny v).products (le_refl (cap v))
  have f : (τ c v)^6 ≤ fault c v L := by
    have d : (τ c v)^6 ≤ err (cap v) (τ c v) := k.2.2.2
    exact d.trans (le_mul_of_one_le_left ((pow_nonneg (h.tiny v).pos.le 6).trans d) h.large)
  have u : eps (τ c v) ≤ travel c v :=
    le_mul_of_one_le_left (rates h.pos v).positive.le (h.tiny v).big
  have j (i : Param) : |Correct.readings (Forge.command c v) (base c v) i| ≤ fault c v L / 100 := by
    have y := Forge.error h.pos lim v i
    change 2^80 * |Correct.readings (Forge.command c v) (base c v) i| ≤ (τ c v)^6 at y
    linarith only [f,y,abs_nonneg (Correct.readings (Forge.command c v) (base c v) i)]
  have q := j .u
  have g := j .y
  have b := j .h
  rw [ordinate] at q
  rw [excess] at g
  rw [velocity,abs_sub_comm] at b
  exact ⟨q,g,b.trans (by linarith only [h.tight v,u,h.travel_pos v])⟩

theorem tip_data (h : Fine c L) (lim : c ≤ Forge.limit) (v : Fixed)
    {f : Fin (size v) → ℝ} {q g : ℝ}
    (hg : |g - (edge (base c v) (tip c v) + (rates h.pos v).kd * up c v p f)| ≤
      fault c v L / 2)
    (hq : let r := rates h.pos v
      |r.c₀*q - (r.c₀*sensor (base c v) (tip c v) + (r.ks-r.kd)*up c v p f)| ≤
        fault c v L / 2) :
    TipData h v p f q g := by
  obtain ⟨a,b,_⟩ := residual h lim v
  have nn := (abs_nonneg _).trans b
  have e : |(rates h.pos v).c₀| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith only [(rates h.pos v).c_lo,(rates h.pos v).c_hi]
  have k := mul_le_mul e a (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at k
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp b,abs_le.mp hg,nn]
  dsimp only at hq ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp k,abs_le.mp hq,nn]

theorem derivative_data (h : Fine c L) (lim : c ≤ Forge.limit) (v : Fixed)
    {b : ℝ} (hb : |b - derivative (base c v) (anchor c v)| ≤ L * travel c v / 2) :
    |b - Forge.velocity c v| ≤ L * travel c v := by
  have k := (residual h lim v).2.2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp k,abs_le.mp hb,h.travel_pos v,
    le_mul_of_one_le_left (h.travel_pos v).le h.large]

end Trial
end
end Bloom.Angular.Sense
