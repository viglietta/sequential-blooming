import Blooming.EmitPlaneCorrect
import Blooming.EmitPlaneReference

namespace Bloom.Plan.EmitPlane.Correct
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
open Reference (RPoint cast Accurate range start round round_error start_center
  pad packet width round_size write read)
noncomputable section

def rational (s : Settings) (x : RPoint) := Sum.elim x s
structure Sample where
  settings : Settings
  point : RPoint
  valid : Admissible settings
  bounded : cast point ∈ region

def approx (m : ℕ) (a : Atom → ℚ) : Ex → ℚ
  | .input i => a i
  | .integer n => (n:ℚ)
  | .neg f => -approx m a f
  | .add f g => approx m a f + approx m a g
  | .sub f g => approx m a f - approx m a g
  | .mul f g => approx m a f * approx m a g
  | .div f g => approx m a f / approx m a g
  | .sqrt f => floorSqrt (approx m a f) m

private theorem sep {p : Cert.Fixed} {x : ℝ} (e : p.Holds x) (h : p.ok = true)
    (u : p.val.positive = true) : 1/(grid : ℝ) ≤ x := by
  have a : 0 < p.val.lo := of_decide_eq_true u
  have b : (1:ℝ) ≤ p.val.lo := by exact_mod_cast (show 1 ≤ p.val.lo by omega)
  exact (div_le_iff₀ scale_pos).mpr (b.trans (e h).1)

private theorem away {p : Cert.Fixed} {x : ℝ} (e : p.Holds x) (h : p.nz = true) :
    1/(grid:ℝ) ≤ |x| := by
  obtain ⟨k,r⟩ := Bool.and_eq_true _ _ |>.mp h
  rcases Bool.or_eq_true _ _ |>.mp r with a|a
  · exact (sep e k a).trans (le_abs_self _)
  exact (sep e.neg k a).trans (neg_le_abs _)

theorem transfer {I : Type} (x : I → Atom → ℝ) (y : ℕ → I → Atom → ℚ)
    (inside : ∀ a, Brackets (extra bounds) (x a))
    (z : ∀ i, Accurate (fun a => x a i) (fun m a => y m a i))
    (f : Ex) (ok : (Expr.slope (extra bounds) (.inl .u) f).ok = true) :
    Accurate (fun a => Expr.eval realRoot (x a) f) (fun m a => approx m (y m a) f) := by
  have h : 0 < 1/(grid:ℝ) := one_div_pos.mpr scale_pos
  induction f with
  | input i => exact z i
  | integer n =>
    simp only [Expr.eval,approx]
    have k := Accurate.exact_value (I:=I) (f:=fun _ => (n:ℚ))
      (a:=max 1 |(n:ℝ)|) (le_max_left ..) (fun _ => by simp)
    simpa only [Rat.cast_intCast] using k
  | neg f ih => exact (ih ok).neg
  | add f g a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact (a u).add (b v)
  | sub f g a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact (a u).sub (b v)
  | mul f g a b =>
    change ((Expr.slope (extra bounds) (.inl .u) f).ok && (Expr.box (extra bounds) g).ok &&
      ((Expr.box (extra bounds) f).ok && (Expr.slope (extra bounds) (.inl .u) g).ok)) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact (a ok.1.1).mul (b ok.2.2)
  | div f g a b =>
    let r := (Expr.box (extra bounds) g).inv
    change (((Expr.slope (extra bounds) (.inl .u) f).ok &&
      ((Expr.box (extra bounds) f).ok && r.ok && (Expr.slope (extra bounds) (.inl .u) g).ok)) &&
      r.ok && (Expr.box (extra bounds) g).nz) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact (a ok.1.1.1).div (b ok.1.1.2.2) h fun x =>
      away (Expr.sound realRoot (inside x) g) ok.2
  | sqrt f ih =>
    change ((Expr.slope (extra bounds) (.inl .u) f).ok && _ && Expr.positive (extra bounds) f) = true at ok
    simp only [Bool.and_eq_true,Expr.positive] at ok
    exact (ih ok.1.1).sqrt h fun x => sep (Expr.sound realRoot (inside x) f) ok.2.1 ok.2.2

theorem approx_accurate (f : Ex) (ok : (Expr.slope (extra bounds) (.inl .u) f).ok = true) :
    Accurate (fun x : Sample => value x.settings (cast x.point) f)
      (fun m x => approx m (rational x.settings x.point) f) := by
  refine transfer (fun x : Sample => arg x.settings (cast x.point))
    (fun _ x => rational x.settings x.point) (fun x => fit x.valid x.bounded) ?_ f ok
  intro i
  cases i with
  | inl i =>
    refine Accurate.exact_value (I:=Sample) (f:=fun x => x.point i) (a:=2) (by norm_num) ?_
    intro x
    have w := range x.bounded i
    change |cast x.point i| ≤ 2
    rw [abs_of_pos w.1]
    exact w.2.le
  | inr i =>
    refine Accurate.exact_value (I:=Sample) (f:=fun x => x.settings i) (a:=2) (by norm_num) ?_
    intro x
    have w := x.valid i
    norm_num [grid] at w
    linarith only [w]

variable {I : Type} {w : I → Word} {p : I → ℕ} {a : I → Atom → ℚ}

theorem approx_fast (t : Len w p) (h : ∀ i, Q w (fun x => a x i)) (f : Ex) :
    Q w (fun x => approx (p x) (a x) f) := by
  induction f with
  | input i => exact h i
  | integer n => exact Q.const n
  | neg _ ih => exact ih.neg
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | div _ _ u v =>
    apply Fast.change (u.mul v.inv)
    intro x
    simp only [approx,div_eq_mul_inv]
  | sqrt _ ih => exact ih.root t

end
end Bloom.Plan.EmitPlane.Correct
