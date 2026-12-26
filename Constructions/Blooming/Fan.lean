module
public import Blooming.Leg

@[expose] public section
namespace Bloom.Spatial.Fan
open Bend
noncomputable section

def run (p : V) : List Bend → V
  | [] => p
  | b::s => b.apply (run p s)
def radius (p : V) : List Bend → ℝ
  | [] => 0
  | b::s => max (size (run p (b::s)) p) (radius p s)
def H (p : V) : List Bend → ℝ
  | [] => 0
  | b::s => |b.delta p| + H p s
def L (p : V) : List Bend → ℝ
  | [] => 0
  | b::s => b.r*b.delta p + L p s
def variation : List Bend → ℝ
  | [] => 0
  | b::s => b.variation + variation s

inductive Patch (p : V) (μ : ℝ) : List Bend → Sheet → Prop
  | start (g : Sheet) (onSheet : g.residual p = 0) : Patch p μ [] g
  | extend {s : List Bend} (b : Bend) (small : b.Small μ)
      (path : Patch p μ s b.child) : Patch p μ (b::s) b.parent

variable {p : V} {μ R B : ℝ} {s : List Bend} {f : Sheet}

theorem hpos (p : V) (s : List Bend) : 0 ≤ H p s := by
  induction s with
  | nil => exact le_rfl
  | cons b s ih => exact add_nonneg (abs_nonneg _) ih

theorem rpos (p : V) (s : List Bend) : 0 ≤ radius p s := by
  induction s with
  | nil => exact le_rfl
  | cons b s ih => exact le_max_of_le_right ih

theorem within (p : V) (s : List Bend) : size (run p s) p ≤ radius p s := by
  cases s with
  | nil => simp [size,run,radius]
  | cons => exact le_max_left ..

theorem center (q : Patch p μ s f) : |f.residual p| ≤ H p s := by
  induction q with
  | start _ e => simp [e,H]
  | extend b _ _ ih =>
    rw [H,show b.parent.residual p = b.delta p + b.child.residual p by
      unfold Sheet.residual delta; ring]
    exact (abs_add_le ..).trans (add_le_add le_rfl ih)

theorem predicted (p : V) (s : List Bend) : |L p s| ≤ H p s := by
  induction s with
  | nil => simp [L,H]
  | cons b s ih =>
    rw [L,H]
    apply (abs_add_le ..).trans (add_le_add _ ih)
    rw [abs_mul,abs_of_nonneg b.lo]
    exact mul_le_of_le_one_left (abs_nonneg _) b.hi

def Bound (p : V) (s : List Bend) (C : ℝ) :=
  |(run p s).1-p.1| ≤ C ∧ |(run p s).2.1-p.2.1| ≤ C ∧
  |(run p s).2.2-p.2.2+L p s| ≤ C ∧ radius p s ≤ C + H p s

private theorem plus {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le ..).trans (add_le_add h k)

theorem control (q : Patch p μ s f) (near : radius p s ≤ R) (height : H p s ≤ B) :
    Bound p s (charge μ R B (variation s) (H p s)) := by
  induction q with
  | start => simp [Bound,charge,run,radius,variation,H,L]
  | @extend s b small path ih =>
    have h0 := hpos p (b::s)
    have rs := (le_max_right _ (radius p s)).trans (show
      max (size (run p (b::s)) p) _ ≤ R from near)
    have hs : H p s ≤ B := (le_add_of_nonneg_left (abs_nonneg _)).trans height
    have rn := (rpos p s).trans rs
    have bn := h0.trans height
    obtain ⟨ax,ay,az,ar⟩ := ih rs hs
    have move := estimate small rn ((center path).trans hs) ((within p s).trans rs)
      ((within p (b::s)).trans near)
    let cb := charge μ R B b.variation |b.delta p|
    let cs := charge μ R B (variation s) (H p s)
    have sum : charge μ R B (variation (b::s)) (H p (b::s)) = cb+cs := by
      unfold cb cs charge; rw [variation,H]; ring
    rw [sum]
    have x : |(run p (b::s)).1 - p.1| ≤ cb+cs := by
      simpa only [run,cb,cs,sub_add_sub_cancel] using plus move.1 ax
    have y : |(run p (b::s)).2.1 - p.2.1| ≤ cb+cs := by
      simpa only [run,cb,cs,sub_add_sub_cancel] using plus move.2.1 ay
    have z : |(run p (b::s)).2.2 - p.2.2 + L p (b::s)| ≤ cb+cs := by
      rw [L,show (run p (b::s)).2.2 - p.2.2 + (b.r*b.delta p + L p s) =
        ((b.apply (run p s)).2.2-(run p s).2.2+b.r*b.delta p)+
        ((run p s).2.2-p.2.2+L p s) by rw [run]; ring]
      exact plus move.2.2 az
    refine ⟨x,y,z,?_⟩
    rw [radius,max_le_iff]
    constructor
    · have zz := plus z (show |-(L p (b::s))| ≤ H p (b::s) by rw [abs_neg];exact predicted ..)
      rw [add_neg_cancel_right] at zz
      exact max_le (x.trans (le_add_of_nonneg_right h0))
        (max_le (y.trans (le_add_of_nonneg_right h0)) zz)
    · have c : 0 ≤ cb := add_nonneg
        (mul_nonneg (by positivity) b.variation_pos)
        (mul_nonneg (mul_nonneg (by norm_num) small.nonneg) (abs_nonneg _))
      exact ar.trans (add_le_add (le_add_of_nonneg_left c) (le_add_of_nonneg_left (abs_nonneg _)))

theorem uniform (q : Patch p μ s f) (tiny : μ ≤ 1/16) (pos : 0 ≤ μ)
    (total : variation s ≤ μ) :
    Bound p s (64*μ*H p s) := by
  have c := control q (le_refl _) (le_refl _)
  have rn := rpos p s
  have hn := hpos p s
  have h := mul_le_mul_of_nonneg_left total
    (show 0 ≤ 6*radius p s+2*H p s by positivity)
  have bound : radius p s ≤ 10*H p s := by
    have rh := c.2.2.2
    unfold charge at rh
    linarith [mul_le_mul_of_nonneg_right tiny rn,mul_le_mul_of_nonneg_right tiny hn]
  have b : charge μ (radius p s) (H p s) (variation s) (H p s) ≤ 64*μ*H p s := by
    unfold charge
    linarith [mul_le_mul_of_nonneg_right bound pos]
  exact ⟨c.1.trans b,c.2.1.trans b,c.2.2.1.trans b,c.2.2.2.trans (add_le_add b le_rfl)⟩

end
end Bloom.Spatial.Fan
end
