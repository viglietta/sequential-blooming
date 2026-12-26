import Blooming.EmitPlaneTargets

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast)
noncomputable section

open Cert (Expr realRoot)
def enclosure (f : X) (a b : ℤ) :=
  let z := Expr.box bounds f
  z.ok && decide (a*10^46 ≤ z.val.lo ∧ z.val.hi ≤ b*10^46)

theorem enclose {x : Point} (h : x ∈ region) (f : X) (a b : ℤ)
    (ok : enclosure f a b = true) :
    (a:ℝ)/10000 ≤ Expr.eval realRoot x f ∧ Expr.eval realRoot x f ≤ (b:ℝ)/10000 := by
  unfold enclosure at ok
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨l,r⟩ := of_decide_eq_true v
  obtain ⟨i,j⟩ := Expr.sound realRoot h f u
  have p : (a:ℝ)*10^46 ≤ _ := (show (a:ℝ)*10^46 ≤ ((Expr.box bounds f).val.lo:ℝ)
    by exact_mod_cast l).trans i
  have q := j.trans (show ((Expr.box bounds f).val.hi:ℝ) ≤ (b:ℝ)*10^46 by exact_mod_cast r)
  norm_num [Cert.grid] at p q
  constructor <;> linarith only [p,q]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem cZero_bounds {x : Point} (h : x ∈ region) :
    47437/10000 ≤ Expr.eval realRoot x cZero ∧ Expr.eval realRoot x cZero ≤ 47439/10000 := by
  simpa only [Int.cast_ofNat] using enclose h cZero 47437 47439 (by decide +kernel)

theorem kD_bounds {x : Point} (h : x ∈ region) :
    9301/10000 ≤ Expr.eval realRoot x kD ∧ Expr.eval realRoot x kD ≤ 9304/10000 := by
  simpa only [Int.cast_ofNat] using enclose h kD 9301 9304 (by decide +kernel)

theorem kS_bounds {x : Point} (h : x ∈ region) :
    21734/10000 ≤ Expr.eval realRoot x kS ∧ Expr.eval realRoot x kS ≤ 21736/10000 := by
  simpa only [Int.cast_ofNat] using enclose h kS 21734 21736 (by decide +kernel)

theorem accel_bounds {x : Point} (h : x ∈ region) :
    2771200/10000 ≤ Expr.eval realRoot x accel ∧ Expr.eval realRoot x accel ≤ 2771400/10000 := by
  simpa only [Int.cast_ofNat] using enclose h accel 2771200 2771400 (by decide +kernel)

end
end Bloom.Plan.EmitPlane.Instrument.Forge
