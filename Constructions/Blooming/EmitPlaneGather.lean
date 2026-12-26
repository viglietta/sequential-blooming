import Blooming.EmitPlaneDelay
import Blooming.AngularSmallSeedEnd
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

theorem gather (a : Input)
    (h_u : Fit .u (a .u))
    (h_rs : Fit .rs (a .rs))
    (h_ds : Fit .ds (a .ds))
    (h_ss : Fit .ss (a .ss))
    (h_cs : Fit .cs (a .cs))
    (h_p : Fit .p (a .p))
    (h_r : Fit .r (a .r))
    (h_cot : Fit .cot (a .cot))
    (h_eta : Fit .eta (a .eta))
    (h_kappa : Fit .kappa (a .kappa))
    (h_taper : Fit .taper (a .taper))
    (h_frac : Fit .frac (a .frac))
    (h_alpha : Fit .alpha (a .alpha))
    (h_dr : Fit .dr (a .dr))
    (h_dd : Fit .dd (a .dd))
    (h_off : Fit .off (a .off))
    (h_px : Fit .px (a .px))
    (h_py : Fit .py (a .py))
    (h_pz : Fit .pz (a .pz))
    (h_lower : Fit .lower (a .lower))
    (h_upper : Fit .upper (a .upper))
    (h_axial : Fit .axial (a .axial)) :
    Cert.Brackets zone a := by
  intro i
  change Fit i (a i)
  cases i <;> assumption

def stage (c : ℚ) (v : Fixed) (x : RPoint) :=
  build c v (Blend.fit c v (parameters (digits c v) x) (x .y) (x .h))

def code (c : ℚ) (v : Fixed) (x : RPoint) :=
  bind (stage c v x) (ratio c v along) (ratio c v Ridge.mass) (ratio c v level)

theorem box_basic (c : ℚ) (v : Fixed) (x : RPoint) (hx : Reference.cast x ∈ region)
    (p : 80 ≤ digits c v) :
    Fit .u (code c v x .u) ∧ Fit .rs (code c v x .rs) ∧
    Fit .ds (code c v x .ds) ∧ Fit .ss (code c v x .ss) ∧ Fit .cs (code c v x .cs) ∧
    Fit .px (code c v x .px) ∧ Fit .py (code c v x .py) ∧ Fit .pz (code c v x .pz) ∧
    Fit .axial (code c v x .axial) := by
  obtain ⟨ar,ad,as',ac⟩ := scales hx p
  exact ⟨u_bound hx,ar,ad,as',ac,probe_fits hx p⟩

theorem config_eq (c : ℚ) (v : Fixed) : code c v (agent c v) = raw c v := rfl

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
