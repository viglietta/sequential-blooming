import Blooming.EmitPlaneLaw
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

theorem proof (v : Fixed) (b : Seed (Logic.N (register v))) (dr dd db : ℚ)
    (a : Profile v b) (h : Facts (bind b dr dd db))
    (w : Realizes (bind b dr dd db) b.planes) : b.planes.Positive := by
  apply a.positive _ (kept_static h w).fixed
  exact clear (A:=a.window.axes) (realR b dr dd db).symm (realD b dr dd db).symm
    (realS b dr dd db).symm h w

theorem positive_output {c : ℚ} (pos : 0 < c) (lim : c ≤ limit) (v : Fixed) :
    (output c v).planes.Positive :=
  proof v (output c v) (ratio c v along) (ratio c v Ridge.mass) (ratio c v level)
    (output_profile pos (lim.trans limit_le) v) (facts pos lim v) (realizes pos lim v)

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
