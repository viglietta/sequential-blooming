import Blooming.AngularSmallSenseContact
import Blooming.EmitPlanePass

namespace Bloom.Angular.Sense.Pass
open Logic Pattern
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Scale Reading
open Spatial (Time)
noncomputable section

variable {v : Fixed} {c : ℚ} {L : ℝ}

abbrev Factors (v : Fixed) := Fin (size v) → ℝ

def between (x y : Factors v) (z : ℝ) := fun i => Reading.mix z (x i) (y i)

theorem affine (v : Fixed) (c : ℚ) (p : Probe) (x y : Factors v) (r d z : ℝ) :
    response c v p (between (v:=v) x y z) r d =
      Reading.mix z (response c v p x r d) (response c v p y r d) := by
  unfold response between Reading.mix
  rw [← total_mul,← total_mul,← total_add]
  apply total_congr
  intro i
  ring

abbrev signalL (c : ℚ) (v : Fixed) (f : Factors v) :=
  response c v (panel c v) f ((panel c v) .px) ((panel c v) .py) - lowCap c v
abbrev signalR (c : ℚ) (v : Fixed) (f : Factors v) :=
  response c v (panel c v) f ((panel c v) .rx) ((panel c v) .ry) - highCap c v
abbrev signalT (c : ℚ) (v : Fixed) (f : Factors v) :=
  up c v (panel c v) f + eps (τ c v) * top₀ (register v)

def valid (c : ℚ) (v : Fixed) (f : Factors v) :=
  eps (τ c v) * (1/8) ≤ signalL c v f ∧
  eps (τ c v) * (1/8) ≤ signalR c v f ∧
  ∃ a, signalT c v f = eps (τ c v) * a ∧ InRange (register v) a ∧
    1/8 ≤ stopMark (register v) - a
private theorem mesh (a b u x y e z : ℝ)
    (h : a-u=e*x) (k : b-u=e*y) : Reading.mix z a b - u = e*Reading.mix z x y := by
  unfold Reading.mix
  linear_combination (1-z)*h + z*k

theorem readings (c : ℚ) (v : Fixed) (x y : Bits v) (z : ℝ) :
    let f := between (v:=v) (fractions v x) (fractions v y) z
    let m := (ideal (register v) .ordinary x).between (ideal (register v) .ordinary y) z
    signalL c v f = eps (τ c v) * m.left ∧
    signalR c v f = eps (τ c v) * m.right ∧
    signalT c v f = eps (τ c v) * Reading.mix z (upper (register v) x) (upper (register v) y) := by
  have t : Triangle (panel c v) := Reference.triangle_ok _
  dsimp only [signalL,signalR,signalT,up,Gaps.between]
  rw [affine,affine,affine]
  refine ⟨mesh _ _ _ _ _ _ _ (ordinary_left c v t x) (ordinary_left c v t y),
    mesh _ _ _ _ _ _ _ (ordinary_right c v t x) (ordinary_right c v t y),?_⟩
  have a := ordinary_top c v t x
  have b := ordinary_top c v t y
  unfold Reading.mix τ
  linear_combination (1-z)*a + z*b

theorem legal {x y : Bits v} (pos : 0 < c) {z : ℝ} (l : 0 ≤ z) (r : z ≤ 1)
    (a : Ordinary (register v) x) (b : Ordinary (register v) y) :
    valid c v (between (v:=v) (fractions v x) (fractions v y) z) := by
  have high {u w : ℝ} (h1 : 1/8 ≤ u) (h2 : 1/8 ≤ w) : 1/8 ≤ Reading.mix z u w := by
    unfold Reading.mix
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr r),mul_le_mul_of_nonneg_left h2 l]
  have e : 0 ≤ eps (τ c v) := (rates pos v).positive.le
  have h : Bounds (register v) := (graph v).bounds
  obtain ⟨x1,x2,x3⟩ := large h (p:=.ordinary) a
  obtain ⟨y1,y2,y3⟩ := large h (p:=.ordinary) b
  obtain ⟨q,w,t⟩ := readings c v x y z
  unfold valid
  rw [q,w]
  refine ⟨mul_le_mul_of_nonneg_left (high x1 y1) e,mul_le_mul_of_nonneg_left (high x2 y2) e,
    _,t,mix_range (work_range h a) (work_range h b) l r,?_⟩
  rw [stop_top] at x3 y3
  have k := high x3 y3
  unfold Reading.mix at k ⊢
  linarith only [k]

theorem release (pos : 0 < c) {z : Time} (p : Forge.allowed v .ordinary z) :
    valid c v (between (v:=v) (fractions v (Forge.chosen v))
      (fractions v (Plan.excess (Compact.stop v.b) (Compact.spare v.m v.G.length)
        (Compact.finalBits v.G v.a v.b))) z.val) := by
  have e : 0 ≤ eps (τ c v) := (rates pos v).positive.le
  obtain ⟨q,w,t⟩ := readings c v (Forge.chosen v)
    (Plan.excess (Compact.stop v.b) (Compact.spare v.m v.G.length)
      (Compact.finalBits v.G v.a v.b)) z.val
  unfold valid
  rw [q,w]
  refine ⟨mul_le_mul_of_nonneg_left p.1.1 e,mul_le_mul_of_nonneg_left p.1.2.1 e,_,t,p.2,?_⟩
  have k := p.1.2.2
  rw [Plan.top_eq] at k
  exact k

end
end Bloom.Angular.Sense.Pass
