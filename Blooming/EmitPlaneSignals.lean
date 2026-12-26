import Blooming.EmitPlaneScales
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

open Cert (Expr realRoot)
def buffered (j : Code) (e : X) :=
  let z := Expr.box bounds e
  z.ok && decide ((zone j).lo + 10^27 ≤ z.val.lo ∧ z.val.hi ≤ (zone j).hi - 10^27)

theorem fit_sample {x : RPoint} (h : Reference.cast x ∈ region) (j : Code)
    {p : ℕ} (t : 80 ≤ p) {e : X} (v : Reference.Valid e)
    (g : buffered j e = true) : Fit j (Reference.sample v p x) := by
  unfold buffered at g
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp g
  obtain ⟨l,r⟩ := of_decide_eq_true b
  obtain ⟨k,m⟩ := Expr.sound realRoot h e a
  have y := abs_le.mp ((Reference.sample_error v p h).trans (tiny t))
  have s : ((zone j).lo:ℝ) + 10^27 ≤ (Expr.box bounds e).val.lo := by exact_mod_cast l
  have u : ((Expr.box bounds e).val.hi:ℝ) ≤ (zone j).hi - (10:ℝ)^27 := by exact_mod_cast r
  unfold Fit
  norm_num [Cert.grid,Cert.Box.Holds] at k m ⊢
  constructor <;> linarith only [k,m,y,s,u]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem probe_fits {x : RPoint} (h : Reference.cast x ∈ region)
    {p : ℕ} (t : 80 ≤ p) :
    Fit .px (Reference.sample Reference.nx p x) ∧
    Fit .py (Reference.sample Reference.ny p x) ∧
    Fit .pz (Reference.sample Reference.nz p x) ∧
    Fit .axial (Reference.sample Reference.position_ok p x) :=
  ⟨fit_sample h _ t _ (by decide +kernel),fit_sample h _ t _ (by decide +kernel),
    fit_sample h _ t _ (by decide +kernel),fit_sample h _ t _ (by decide +kernel)⟩

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
