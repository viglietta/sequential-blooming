import Blooming.AngularSmallSenseScale
import Blooming.AngularSmallSenseLoad
import Blooming.ScaleReadings
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}

variable {h : Fine c L} {q g C : ℝ} {u : ℝ} {f : Fin (size v) → ℝ}

def up (c : ℚ) (v : Fixed) (p : Probe) (f : Fin (size v) → ℝ) :=
  response c v p f (p .tx) (p .ty)

structure TipData (h : Fine c L) (v : Fixed) (p : Probe) (f : Fin (size v) → ℝ)
    (q g : ℝ) : Prop where
  direct : |g - ((Forge.gStar c v:ℝ) + (rates h.pos v).kd * up c v p f)| ≤ fault c v L
  lateral : let r := rates h.pos v
    |r.c₀*q - (r.c₀*(Forge.qStar c v:ℝ) + (r.ks-r.kd) * up c v p f)| ≤ fault c v L

theorem TipData.strong (a : TipData h v p f q g)
    (e : up c v p f + eps (τ c v) * top₀ (register v) = eps (τ c v) * u) :
    let r := rates h.pos v
    |g - r.kd*(r.ε*(u-Reading.exitMark (register v)))| ≤ fault c v L ∧
    |r.c₀*q - ((r.ks-r.kd)*(r.ε*(u-Reading.exitMark (register v))) -
      r.ks*Reading.span (register v) r)| ≤ fault c v L := by
  let r := rates h.pos v
  have w : up c v p f = r.ε * u - r.ε * top₀ (register v) := eq_sub_of_add_eq e
  have b := a.direct
  have z := a.lateral
  rw [(base_tip h.pos v).1,w] at b
  dsimp only at z
  rw [(base_tip h.pos v).2,w] at z
  refine ⟨?_,?_⟩
  · convert b using 3
    unfold r
    ring
  · convert z using 3
    unfold r
    ring

theorem TipData.tip (a : TipData h v p f q g)
    (e : up c v p f + eps (τ c v) * top₀ (register v) = eps (τ c v) * u) :
    Reading.Tip (register v) (rates h.pos v) u q g := by
  have k : fault c v L ≤ (rates h.pos v).ε / 1000 :=
    (h.tight v).trans (by
      change (rates h.pos v).ε / _ ≤ _
      linarith only [(rates h.pos v).positive])
  exact ⟨(a.strong e).1.trans k,(a.strong e).2.trans k⟩

theorem TipData.fractional (a : TipData h v p f q g) :
    ∃ u, Reading.Tip (register v) (rates h.pos v) u q g := by
  have ne : eps (τ c v) ≠ 0 := (rates h.pos v).positive.ne'
  exact ⟨_,a.tip (mul_div_cancel₀ _ ne).symm⟩

theorem TipData.decoded {b : Bits v} (a : TipData h v p (fractions v b) q g)
    (z : Triangle p) :
    Reading.Tip (register v) (rates h.pos v) (Reading.upper (register v) b) q g :=
  a.tip (ordinary_top _ v z b)

end
end Bloom.Angular.Sense
