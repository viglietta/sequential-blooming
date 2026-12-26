import Blooming.EmitPlaneReference
import Blooming.EmitPlaneSetup

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

def truth := Classical.choose reference_root.exists

theorem at_root : truth ∈ region ∧ Tangent.Zero truth :=
  Classical.choose_spec reference_root.exists

private theorem root_input (i : Param) :
    Accurate (fun _ : Unit => truth i) (fun m _ => solution m i) := by
  refine ⟨2,by norm_num,0,fun m _ _ => ⟨?_,?_⟩⟩
  · have g := range at_root.1 i
    rw [abs_of_pos g.1]
    exact g.2.le
  have h := (dist_le_pi_dist (cast (solution m)) truth i).trans
    (solution_error m at_root.1 at_root.2)
  rw [Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [rad_bounds.2]) (dyadic_pos m).le)

def Valid (f : Expr Param) := (Expr.slope bounds .u f).ok = true

theorem delay {f : Expr Param} (s : Valid f) :
    ∃ d : ℕ, ∀ m, |(approx (m+d) (solution (m+d)) f:ℝ) - Expr.eval realRoot truth f|
        ≤ dyadic m := by
  obtain ⟨C,h,p,v⟩ := transfer (fun _ : Unit => truth) (fun m _ => solution m)
    (fun _ => at_root.1) root_input f s
  have pos := zero_lt_one.trans_le h
  obtain ⟨e,g⟩ := eventually_small (inv_pos.mpr pos)
  let d := max p e
  refine ⟨d,fun m => ?_⟩
  apply (v (m+d) (by dsimp [d];omega) ()).2.trans
  have a : C*dyadic d ≤ 1 := (mul_le_mul_of_nonneg_left (g d (le_max_right ..)) pos.le).trans
    (mul_inv_cancel₀ pos.ne').le
  have b : dyadic (m+d) = dyadic m * dyadic d := by
    rw [dyadic,dyadic,dyadic,pow_add]
    ring
  rw [b]
  linarith only [mul_le_mul_of_nonneg_left a (dyadic_pos m).le]

variable {f : Expr Param} {I : Type} {w : I → Word} {p : I → ℕ}

def measured (s : Valid f) (m : ℕ) :=
  approx (m+Classical.choose (delay s)) (solution (m+Classical.choose (delay s))) f

theorem measured_fast (s : Valid f) (h : Len w p) :
    Q w (fun x => measured s (p x)) := by
  have a := h.add (Len.const (Classical.choose (delay s)))
  exact approx_fast (a:=fun x => solution (p x+Classical.choose (delay s)))
    a (solution_fast a) f

theorem measured_error (s : Valid f) (m : ℕ) :
    |(measured s m:ℝ) - Expr.eval realRoot truth f| ≤ dyadic m :=
  Classical.choose_spec (delay s) m

end
end Bloom.Plan.EmitPlane.Reference
