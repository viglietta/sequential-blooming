module
public import Blooming.Sheet
@[expose] public section
namespace Bloom.Spatial
noncomputable section

def size (x y : V) := max |x.1-y.1| (max |x.2.1-y.2.1| |x.2.2-y.2.2|)
theorem limits {x y : V} {R : ℝ} (h : size x y ≤ R) :
    |x.1-y.1| ≤ R ∧ |x.2.1-y.2.1| ≤ R ∧ |x.2.2-y.2.2| ≤ R := by
  simpa [size] using h

private theorem ab {x y a b : ℝ} (u : |x| ≤ a) (v : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le x y).trans (add_le_add u v)

private theorem mult {x y a b : ℝ} (u : |x| ≤ a) (v : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)

theorem Sheet.jump (f : Sheet) {p x : V} {R : ℝ} (h : size x p ≤ R) :
    |f.atP x - f.atP p| ≤ f.slope * R := by
  rw [show f.atP x - f.atP p = f.a*(x.1-p.1)+f.b*(x.2.1-p.2.1) by unfold atP; ring,
    slope,add_mul]
  exact ab (mult le_rfl (limits h).1) (mult le_rfl (limits h).2.1)

namespace Bend
variable {μ R H : ℝ} {x y p : V} {b : Bend}

structure Small (b : Bend) (μ : ℝ) : Prop where
  nonneg : 0 ≤ μ
  tiny : μ ≤ 1/16
  child : b.child.slope ≤ μ
  parent : b.parent.slope ≤ μ

theorem variation_pos (b : Bend) : 0 ≤ b.variation := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem drift (b : Bend) (h : size x p ≤ R) :
    |b.delta x - b.delta p| ≤ b.variation * R := by
  rw [show b.delta x - b.delta p =
    (b.child.a-b.parent.a)*(x.1-p.1)+(b.child.b-b.parent.b)*(x.2.1-p.2.1) by
      unfold delta Sheet.atP; ring,variation,add_mul]
  exact ab (mult le_rfl (limits h).1) (mult le_rfl (limits h).2.1)

theorem Small.scales (k : Small b μ) : 1 ≤ b.scale ∧ |b.scale-2| ≤ 5*μ^2 := by
  have a : ∀ f : Sheet, f.slope ≤ μ → |f.a| ≤ μ ∧ |f.b| ≤ μ := by
    intro f h; unfold Sheet.slope at h
    exact ⟨by linarith [abs_nonneg f.b],by linarith [abs_nonneg f.a]⟩
  have h := ab (mult (a _ k.child).1 (a _ k.parent).1) (mult (a _ k.child).2 (a _ k.parent).2)
  have lo := mul_le_mul b.child.length_ge b.parent.length_ge zero_le_one (by linarith [b.child.length_ge])
  have hi := mul_le_mul (Sheet.length_le k.child) (Sheet.length_le k.parent)
    (by linarith [b.parent.length_ge]) (by positivity)
  have t : μ^2 ≤ 1 := by nlinarith [k.nonneg,k.tiny]
  have q := mul_le_mul_of_nonneg_left t (sq_nonneg μ)
  simp only [scale,Sheet.raw,dot,neg_mul_neg,mul_one]
  rw [abs_le] at h ⊢
  constructor
  · nlinarith [k.nonneg,k.tiny]
  · constructor <;> linarith [sq_nonneg μ]

theorem residual_bound (k : Small b μ) (r : 0 ≤ R)
    (center : |b.child.residual p| ≤ H) (h : size x p ≤ R) :
    |b.child.residual x| ≤ 2*R+H := by
  have t := (b.child.jump h).trans
    (mul_le_of_le_one_left r (k.child.trans (by linarith [k.tiny])))
  have u := ab (ab (limits h).2.2 (show |-(b.child.atP x-b.child.atP p)| ≤ R by
    rw [abs_neg]; exact t)) center
  rw [show b.child.residual x = (x.2.2-p.2.2 + -(b.child.atP x-b.child.atP p)) +
    b.child.residual p by unfold Sheet.residual;ring, two_mul]
  exact u

private theorem remove {D r z v : ℝ} (k : 1 ≤ D) (l : 0 ≤ r) (u : r ≤ 1)
    (e : D*z = r*v) : |z| ≤ |v| := by
  calc
    _ ≤ D*|z| := le_mul_of_one_le_left (abs_nonneg _) k
    _ = r*|v| := by
      simpa only [abs_mul,abs_of_nonneg l,abs_of_nonneg (show 0 ≤ D by linarith)] using congrArg abs e
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) u

def charge (μ R H m L : ℝ) := (6*R+2*H)*m + (2*μ)*L

theorem estimate (k : Small b μ) (r : 0 ≤ R) (center : |b.child.residual p| ≤ H)
    (hx : size x p ≤ R) (hy : size (b.apply x) p ≤ R) :
    let y := b.apply x
    let c := charge μ R H b.variation |b.delta p|
    |y.1-x.1| ≤ c ∧ |y.2.1-x.2.1| ≤ c ∧ |y.2.2-x.2.2+b.r*b.delta p| ≤ c := by
  intro y c
  have g := ab (residual_bound k r center hy) (residual_bound k r center hx)
  have d : |b.sumΔ x y - 2*b.delta p| ≤ 2*(b.variation*R) := by
    rw [show b.sumΔ x y-2*b.delta p = (b.delta y-b.delta p)+(b.delta x-b.delta p) by
      unfold sumΔ;ring,two_mul (b.variation*R)]
    exact ab (b.drift hy) (b.drift hx)
  have w : |b.sumΔ x y| ≤ 2*(b.variation*R)+2*|b.delta p| := by
    simpa only [sub_add_cancel,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] using
      ab d (le_refl |2*b.delta p|)
  obtain ⟨lo,s⟩ := k.scales
  have raw := b.exact_equation x (by linarith)
  have v := b.variation_pos
  have a : 0 ≤ H := (abs_nonneg _).trans center
  have h := k.child
  unfold Sheet.slope at h
  have mn := k.nonneg
  have sm := k.tiny
  have lateral (z u u' : ℝ) (hu : |u| ≤ μ) (hv : |u-u'| ≤ b.variation)
      (e : b.scale*z = b.r*(b.gap x y * -u' - (b.gap x y+b.sumΔ x y)* -u)) : |z| ≤ c := by
    rw [show b.gap x y * -u' - (b.gap x y+b.sumΔ x y)* -u =
      b.gap x y*(u-u')+u*b.sumΔ x y by ring] at e
    apply (remove lo b.lo b.hi e).trans
    apply (ab (mult g hv) (mult hu w)).trans
    unfold c charge
    linarith [mul_le_mul_of_nonneg_right (show μ ≤ 1 by linarith) (mul_nonneg v r)]
  refine ⟨lateral _ b.child.a b.parent.a (by linarith [abs_nonneg b.child.b])
    (le_add_of_nonneg_right (abs_nonneg _)) (congrArg Prod.fst raw),
    lateral _ b.child.b b.parent.b (by linarith [abs_nonneg b.child.a])
    (le_add_of_nonneg_left (abs_nonneg _)) (congrArg (fun p => p.2.1) raw),?_⟩
  have z : b.scale*(y.2.2-x.2.2) = b.r*(b.gap x y*1-(b.gap x y + b.sumΔ x y)*1) :=
    congrArg (fun p => p.2.2) raw
  have eq : b.scale*(y.2.2-x.2.2+b.r*b.delta p) =
      b.r*((b.scale-2)*b.delta p + -(b.sumΔ x y-2*b.delta p)) := by
    linear_combination z
  apply (remove lo b.lo b.hi eq).trans
  have dn := d
  rw [← abs_neg] at dn
  apply (ab (mult s (le_refl |b.delta p|)) dn).trans
  unfold c charge
  have j : 5*μ^2 ≤ 2*μ := by nlinarith
  linarith [mul_le_mul_of_nonneg_right j (abs_nonneg (b.delta p)),mul_nonneg r v,mul_nonneg a v]
end Bend
end
end Bloom.Spatial
end
