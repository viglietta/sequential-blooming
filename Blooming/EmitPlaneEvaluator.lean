import Blooming.EmitPlaneAccurate

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

abbrev RPoint := Param → ℚ
def cast (a : RPoint) : Point := fun i => a i
abbrev InBox := {a : RPoint // cast a ∈ region}

def approx (m : ℕ) (a : RPoint) : Expr Param → ℚ
  | .input i => a i
  | .integer n => (n:ℚ)
  | .neg f => -approx m a f
  | .add f g => approx m a f + approx m a g
  | .sub f g => approx m a f - approx m a g
  | .mul f g => approx m a f * approx m a g
  | .div f g => approx m a f / approx m a g
  | .sqrt f => floorSqrt (approx m a f) m

theorem range {a : Point} (p : a ∈ region) (i : Param) : 0 < a i ∧ a i < 2 := by
  have t : (bounds i).Holds (a i * (grid:ℝ)) := p i
  cases i <;> norm_num [bounds,Box.Holds,centerTick,grid] at t <;>
    constructor <;> linarith only [t]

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

theorem transfer {I : Type} (x : I → Point) (y : ℕ → I → RPoint)
    (inside : ∀ a, x a ∈ region)
    (z : ∀ i, Accurate (fun a => x a i) (fun m a => y m a i))
    (f : Expr Param) (ok : (Expr.slope bounds .u f).ok = true) :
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
    change ((Expr.slope bounds .u f).ok && (Expr.box bounds g).ok &&
      ((Expr.box bounds f).ok && (Expr.slope bounds .u g).ok)) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact (a ok.1.1).mul (b ok.2.2)
  | div f g a b =>
    let r := (Expr.box bounds g).inv
    change (((Expr.slope bounds .u f).ok &&
      ((Expr.box bounds f).ok && r.ok && (Expr.slope bounds .u g).ok)) &&
      r.ok && (Expr.box bounds g).nz) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact (a ok.1.1.1).div (b ok.1.1.2.2) h fun x =>
      away (Expr.sound realRoot (inside x) g) ok.2
  | sqrt f ih =>
    change ((Expr.slope bounds .u f).ok && _ && Expr.positive bounds f) = true at ok
    simp only [Bool.and_eq_true,Expr.positive] at ok
    exact (ih ok.1.1).sqrt h fun x => sep (Expr.sound realRoot (inside x) f) ok.2.1 ok.2.2

theorem approx_accurate (f : Expr Param) (ok : (Expr.slope bounds .u f).ok = true) :
    Accurate (fun x : InBox => Expr.eval realRoot (cast x.1) f)
      (fun m x => approx m x.1 f) := by
  refine transfer (fun x : InBox => cast x.1) (fun _ x => x.1) Subtype.property ?_ f ok
  intro i
  refine Accurate.exact_value (I:=InBox) (f:=fun x => x.1 i) (a:=2) (by norm_num) ?_
  intro x
  have w := range x.2 i
  change |cast x.1 i| ≤ 2
  rw [abs_of_pos w.1]
  exact w.2.le

end
end Bloom.Plan.EmitPlane.Reference
