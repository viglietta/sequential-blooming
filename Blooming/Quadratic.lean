module
public import Blooming.Fan

@[expose] public section
namespace Bloom.Spatial.Fan
open Bend
noncomputable section
variable {p : V} {μ : ℝ} {s : List Bend} {f : Sheet}

theorem variation_pos (s : List Bend) : 0 ≤ variation s := by
  induction s with
  | nil => exact le_refl _
  | cons b s ih => exact add_nonneg b.variation_pos ih

theorem offset (q : Patch p μ s f) (tiny : μ ≤ 1/16) (pos : 0 ≤ μ)
    (total : variation s ≤ μ) (b : Bend) :
    |b.delta (run p s) - b.delta p| ≤ b.variation * (64*μ*H p s) := by
  let y : V := ((run p s).1,(run p s).2.1,p.2.2)
  have h := uniform q tiny pos total
  have h0 : size y p ≤ 64*μ*H p s := by
    have w := hpos p s
    exact max_le h.1 (max_le h.2.1 (by change |p.2.2-p.2.2| ≤ _;rw [sub_self,abs_zero];positivity))
  exact b.drift (x:=y) h0

theorem sharper (q : Patch p μ s f) (tiny : μ ≤ 1/16) (pos : 0 ≤ μ)
    (total : variation s ≤ μ) :
    |(run p s).2.2 - p.2.2 + L p s| ≤ (5*μ^2+128*μ*variation s)*H p s := by
  induction q with
  | start => simp [run,L,H]
  | @extend s b small path ih =>
    have tot : variation s ≤ μ := (le_add_of_nonneg_left b.variation_pos).trans total
    specialize ih tot
    let x := run p s
    let y := b.apply x
    have hh : H p s ≤ H p (b::s) := le_add_of_nonneg_left (abs_nonneg _)
    have step : |b.sumΔ x y - 2*b.delta p| ≤ 128*μ*b.variation*H p (b::s) := by
      have d0 : |b.delta x-b.delta p| ≤ b.variation*(64*μ*H p (b::s)) :=
        (offset path tiny pos tot b).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hh (by positivity)) b.variation_pos)
      have d1 := offset (.extend b small path) tiny pos total b
      rw [show b.sumΔ x y - 2*b.delta p = (b.delta y-b.delta p)+(b.delta x-b.delta p)
          by unfold sumΔ;ring]
      exact (abs_add_le ..).trans ((add_le_add d1 d0).trans (by apply le_of_eq;ring))
    obtain ⟨lo,sc⟩ := small.scales
    have z : b.scale*(y.2.2-x.2.2) = b.r*(b.gap x y*1-(b.gap x y + b.sumΔ x y)*1) :=
      congrArg (fun p => p.2.2) (b.exact_equation x (by linarith))
    have eq : b.scale*(y.2.2-x.2.2+b.r*b.delta p) =
        b.r*((b.scale-2)*b.delta p - (b.sumΔ x y-2*b.delta p)) := by
      linear_combination z
    have hd : |y.2.2-x.2.2+b.r*b.delta p| ≤
        5*μ^2*|b.delta p|+128*μ*b.variation*H p (b::s) := by
      apply (le_mul_of_one_le_left (abs_nonneg _) lo).trans
      rw [← abs_of_nonneg (show 0 ≤ b.scale by linarith), ← abs_mul,eq,abs_mul,abs_of_nonneg b.lo]
      apply (mul_le_of_le_one_left (abs_nonneg _) b.hi).trans
      apply (abs_sub ..).trans (add_le_add _ step)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right sc (abs_nonneg _)
    rw [L,show (run p (b::s)).2.2 - p.2.2 + (b.r*b.delta p + L p s) =
      (y.2.2-x.2.2+b.r*b.delta p)+(x.2.2-p.2.2+L p s) by rw [run];unfold x y;ring]
    apply (abs_add_le ..).trans ((add_le_add hd ih).trans _)
    have v := variation_pos s
    rw [H,variation]
    linarith [mul_nonneg (mul_nonneg pos v) (abs_nonneg (b.delta p))]

theorem quadratic (q : Patch p μ s f) (tiny : μ ≤ 1/16) (pos : 0 ≤ μ)
    (total : variation s ≤ μ) :
    |(run p s).2.2 - p.2.2 + L p s| ≤ 133*μ^2*H p s := by
  apply (sharper q tiny pos total).trans
  apply mul_le_mul_of_nonneg_right _ (hpos p s)
  linarith [mul_le_mul_of_nonneg_left total pos]

def remaining (p : V) : List Bend → ℝ
  | [] => 0
  | b::s => (1-b.r)*b.delta p + remaining p s

theorem telescope (q : Patch p μ s f) :
    p.2.2 - L p s = f.atP p + remaining p s := by
  induction q with
  | start _ h =>
    rw [L,remaining,sub_zero,add_zero]
    exact sub_eq_zero.mp h
  | extend b _ _ h =>
    rw [L,remaining,delta];linarith

theorem terminal (q : Patch p μ s f) (tiny : μ ≤ 1/16) (pos : 0 ≤ μ)
    (total : variation s ≤ μ) :
    |(run p s).2.2 - (f.atP p + remaining p s)| ≤ 133*μ^2*H p s := by
  rw [← telescope q,show (run p s).2.2 - (p.2.2-L p s) = (run p s).2.2 - p.2.2+L p s by ring]
  exact quadratic q tiny pos total
end
end Bloom.Spatial.Fan
end
