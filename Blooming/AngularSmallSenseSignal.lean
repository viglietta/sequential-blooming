import Blooming.AngularSmallSenseSupremum
import Blooming.CornerStartSpin
import Blooming.PanelTipSize
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

namespace Dock
def wallAxis (x : Sample) (u : Fin (dim x) → Time) := moveAxis x u (wallNormal x)
def signal (x : Sample) (u : Fin (dim x) → Time) (P : V) :=
  dot x.axes.S (mapW x.input (body x) u P)

theorem signal_size (h : Angular.Sense.Fine z (allowance z))
    (big : 2000000000 ≤ allowance z) (e : x.seed = Forge.output z x.input)
    (o : (u (Spatial.Panel.gate (size x.input))).val = 1)
    {P : V} (j : dot (wallNormal x) P = wallOffset x) (m : |dot x.axes.R P| ≤ 5000)
    (n : |dot x.axes.D P| ≤ 5000) :
    |signal x u P| ≤ travel z x.input * 11001 := by
  obtain ⟨y,r,_,_,a⟩ := generated_signal h.pos h.limit e u P j m n
  have same : mapW x.input (body x) u P = y := by
    apply ((body x).action.inject u ((body x).tree.path (origin x.input)) _ _).mp
    exact ((body x).common u (wall x.input) (origin x.input) P).trans r
  rw [o,sub_self,zero_mul,zero_mul,add_zero] at a
  have q := a.trans (tip_size h big x.input)
  have k := response_le h (bounded (v:=x.input) u) m n
  rw [signal,same]
  have aux {w m a : ℝ} (p : |w-m| ≤ a) (r : |m| ≤ a*11000) :
      |w| ≤ a*11001 := by rw [abs_le];constructor <;> linarith only [abs_le.mp p,abs_le.mp r]
  exact aux q k

private theorem limited {n p a : V} {d : ℝ} (j : Spatial.sq n = 1)
    (p₀ : mag p ≤ 1) (d₀ : |d| ≤ 1) (k : mag a ≤ 2) :
    |dot a (p - (dot n p - d) • n)| ≤ 5000 := by
  rw [dot_minus,dot_right]
  have m := (mag_unit j).le
  have q := (abs_sub _ _).trans (add_le_add (Start.dot_bound m p₀) d₀)
  have t := mul_le_mul q (Start.dot_bound k m) (abs_nonneg _) (by norm_num)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add (Start.dot_bound k p₀) t).trans (by norm_num)

theorem wallAxis_unit (x : Sample) (u : Fin (dim x) → Time) : Spatial.sq (wallAxis x u) = 1 := by
  have l := Contact.paired (body x) u (Local.W x) (wallNormal x) 0 (wallNormal x) 0
  rw [sub_zero] at l
  exact l.trans ((body x).unit (Local.W x))

def weighted (x : Sample) (u : Fin (dim x) → Time) := (-gainA x u) • wallAxis x u

private theorem level {n : ℕ} (d : Solid n) (s : Fin n → Time)
    (f g : Fin (n+1)) (p a : V) :
    dot a (d.relative s f g p) =
    dot (d.world s g a - d.world s g 0) (d.world s f p) -
    dot (d.world s g a - d.world s g 0) (d.world s g 0) := by
  rw [←Solid.dot_diff,←Solid.common d s f g p,Contact.paired,sub_zero,sub_zero]

private theorem pullback {n : ℕ} (d : Solid n) (s : Fin n → Time)
    (f g : Fin (n+1)) (p r : V) (j : d.world s f r = p + d.world s g 0) :
    mag (d.relative s f g r) = mag p := by
  have t := Contact.paired d s g (d.relative s f g r) 0 (d.relative s f g r) 0
  rw [Solid.common,j,sub_zero,add_sub_cancel_right] at t
  exact congrArg Real.sqrt t.symm

private theorem moving_level {n : ℕ} (d : Solid n) (s : Fin n → Time)
    (f g : Fin (n+1)) (r a b : V) (j : d.world s f r = b) :
    dot a (d.relative s f g r) =
    dot (d.world s g a - d.world s g 0) b -
    dot (d.world s g a - d.world s g 0) (d.world s g 0) := by rw [level,j]

private theorem moving_signed {n : ℕ} (d : Solid n) (s : Fin n → Time)
    (f g : Fin (n+1)) (r b : V) (j : d.world s f r = b) :
    d.signed s f g r =
    dot (d.world s g (d.plane g) - d.world s g 0) b -
    dot (d.world s g (d.plane g) - d.world s g 0) (d.world s g 0) - d.offset g := by
  rw [Solid.signed,level,j]

def intercept (x : Sample) (u : Fin (dim x) → Time) :=
  dot (vectorQ x u) (viewW x u 0) - shiftQ x u - gainA x u * wallOffset x

theorem shifted_reading (h : Angular.Sense.Fine z (allowance z))
    (big : 2000000000 ≤ allowance z) (e : x.seed = Forge.output z x.input)
    (o : (u (Spatial.Panel.gate (size x.input))).val = 1)
    (k : |wallOffset x| ≤ 1) {p : V} (a : mag p ≤ 1) :
    |dot (vectorQ x u - weighted x u) p + intercept x u| ≤ travel z x.input * 11001 := by
  obtain ⟨r,j⟩ := (body x).onto u 0 (p + viewW x u 0)
  have b : mag ((body x).relative u 0 (Local.W x) r) ≤ 1 :=
    (pullback (body x) u 0 (Local.W x) p r j).trans_le a
  have d := signal_size h big e o (projection x.input (body x) u 0 r)
    (limited ((body x).unit (Local.W x)) b k x.axes.radial)
    (limited ((body x).unit (Local.W x)) b k x.axes.depth)
  suffices eq : signal x u (projectW x.input (body x) u 0 r) =
      dot (vectorQ x u - weighted x u) p + intercept x u by rw [←eq]; exact d
  refine (reported x.input (body x) u 0 r x.axes).trans ?_
  refine (congrArg₂ (fun a b => a + gainA x u * b)
    (moving_level (body x) u 0 (origin x.input) r x.axes.S _ j)
    (moving_signed (body x) u 0 (Local.W x) r _ j)).trans ?_
  change dot (vectorQ x u) (p + viewW x u 0) - shiftQ x u +
    gainA x u * (dot (wallAxis x u) (p + viewW x u 0) -
      dot (wallAxis x u) (viewW x u 0) - wallOffset x) = _
  rw [intercept,dot_plus,dot_plus,weighted,dot_swap (_-_) p,dot_minus,
    dot_swap p,dot_swap p,dot_left]
  ring

private theorem ray {a : V} {t b : ℝ} (p : 0 < t)
    (g : ∀ y, mag y ≤ 1 → |dot a y + b| ≤ t * 11001) :
    mag a ≤ 22002*t := by
  by_cases l : 0 < Spatial.sq a
  · have m := g _ (mag_unit (dir_unit l)).le
    have q := g _ (mag_zero.le.trans zero_le_one)
    have j : dot a (dir a) = mag a := by
      conv => lhs; arg 1; rw [←reconstruct l]
      rw [dot_left,show dot (dir a) (dir a) = 1 from dir_unit l,mul_one]
    have r : dot a 0 = 0 := by simp [dot]
    change |dot a (dir a) + _| ≤ _ at m
    change |dot a 0 + _| ≤ _ at q
    rw [j] at m
    rw [r] at q
    linarith only [abs_le.mp m,abs_le.mp q]
  rw [mag,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt l)]
  exact mul_nonneg (by norm_num) p.le

theorem estimate (h : Angular.Sense.Fine z (allowance z))
    (big : 2000000000 ≤ allowance z) (e : x.seed = Forge.output z x.input)
    (o : (u (Spatial.Panel.gate (size x.input))).val = 1)
    (k : |wallOffset x| ≤ 1) :
    mag (vectorQ x u - weighted x u) ≤ 22002 * travel z x.input :=
  ray (b:=intercept x u) (h.travel_pos _) fun _ => shifted_reading h big e o k

end Dock
end
end Bloom.Plan.MeshCert.Accuracy
