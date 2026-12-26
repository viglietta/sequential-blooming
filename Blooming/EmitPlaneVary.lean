import Blooming.EmitPlaneTriangle
import Blooming.Panel

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

open Filter Topology

theorem slowdown {f : Expr Param} (s : Valid f) :
    ∃ d : ℕ, ∀ m, ∀ x : InBox, |(approx (m+d) x.1 f:ℝ) - Expr.eval realRoot (cast x.1) f|
        ≤ dyadic m := by
  obtain ⟨C,h,p,v⟩ := approx_accurate f s
  have pos := zero_lt_one.trans_le h
  obtain ⟨e,g⟩ := eventually_small (inv_pos.mpr pos)
  let d := max p e
  refine ⟨d,fun m x => ?_⟩
  apply (v (m+d) (by dsimp [d];omega) x).2.trans
  have a : C*dyadic d ≤ 1 := (mul_le_mul_of_nonneg_left (g d (le_max_right ..)) pos.le).trans
    (mul_inv_cancel₀ pos.ne').le
  have b : dyadic (m+d) = dyadic m * dyadic d := by
    rw [dyadic,dyadic,dyadic,pow_add]
    ring
  rw [b]
  linarith only [mul_le_mul_of_nonneg_left a (dyadic_pos m).le]

variable {f : Expr Param} {I : Type} {w : I → Word} {p : I → ℕ} {a : I → RPoint}

def sample (h : Valid f) (m : ℕ) (x : RPoint) :=
  approx (m+Classical.choose (slowdown h)) x f

theorem sample_fast (h : Valid f) (t : Len w p) (u : ∀ i, Q w (fun j => a j i)) :
    Q w (fun j => sample h (p j) (a j)) :=
  approx_fast (a:=a) (t.add (Len.const _)) u f

theorem sample_error (h : Valid f) (m : ℕ) {x : RPoint} (hx : cast x ∈ region) :
    |(sample h m x:ℝ) - Expr.eval realRoot (cast x) f| ≤ dyadic m :=
  Classical.choose_spec (slowdown h) m ⟨x,hx⟩

variable {𝓖 : Filter I} {x : Point}
theorem continuity (hx : x ∈ region) (h : ∀ i, Tendsto (fun j => (a j i:ℝ)) 𝓖 (𝓝 (x i)))
    (ok : Valid f) :
    Tendsto (fun i => Expr.eval realRoot (cast (a i)) f) 𝓖 (𝓝 (Expr.eval realRoot x f)) := by
  unfold Valid at ok
  induction f with
  | input i => exact h i
  | integer n => exact tendsto_const_nhds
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
    exact (a ok.1.1.1).div (b ok.1.1.2.2)
      (Cert.Fixed.nonzero (Expr.sound realRoot hx g) ok.2)
  | sqrt f ih =>
    change ((Expr.slope bounds .u f).ok && _ && Expr.positive bounds f) = true at ok
    simp only [Bool.and_eq_true,Expr.positive] at ok
    exact (ih ok.1.1).sqrt

theorem sample_limit (hc : Valid f) (hx : x ∈ region)
    (h : ∀ i, Tendsto (fun j => (a j i:ℝ)) 𝓖 (𝓝 (x i)))
    (b : ∀ i, cast (a i) ∈ region) (m : Tendsto (fun i => dyadic (p i)) 𝓖 (𝓝 0)) :
    Tendsto (fun j => (sample hc (p j) (a j):ℝ)) 𝓖 (𝓝 (Expr.eval realRoot x f)) := by
  have u := continuity (a:=a) hx h hc
  have l := u.sub m
  have r := u.add m
  rw [sub_zero] at l
  rw [add_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l r ?_ ?_
  · intro i
    linarith only [abs_le.mp (sample_error hc (p i) (b i))]
  · intro i
    linarith only [abs_le.mp (sample_error hc (p i) (b i))]

def position := V.dot edge (node 6 - O)
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem position_ok : Valid position := by unfold Valid; decide +kernel
theorem nx : Valid normal.x := by unfold Valid; decide +kernel
theorem ny : Valid normal.y := by unfold Valid; decide +kernel
theorem nz : Valid normal.z := by unfold Valid; decide +kernel

end
end Bloom.Plan.EmitPlane.Reference
