import Blooming.PanelCut
import Blooming.PanelOrder
import Blooming.EmitPlaneSetup

namespace Bloom.Plan.EmitPlane.Instrument
open Compact.Emit Angular.Fan Spatial
noncomputable section
variable {v : Fixed} {c : ℚ} {p : Probe} {s : Seed (size v)}

open Panel.Strip
variable {d : Setup}

theorem Range.clear (a : Range d) (hc : 0 < c) (one : c ≤ 1/4096)
    (taper : ((build c v d).taper:ℝ) ≤ 1/100) (cot : (d.cot:ℝ) ≤ 9/10)
    (h : (build c v d).planes.Positive) :
    ∃ f : Panel.Strip h.body, f.Clearance := by
  have r := a.fan hc one v
  have i := a.fine c v
  exact r.motion i (true_order hc (one.trans (by norm_num)) a.triangle
    (fun _ => rfl) r i) taper cot h

theorem Range.sky (a : Range d) (hc : 0 < c) (one : c ≤ 1/4096)
    (taper : ((build c v d).taper:ℝ) ≤ 1/100) (cot : (d.cot:ℝ) ≤ 9/10)
    (h : (build c v d).planes.Positive) :
    Route.Sky (register v) Route.read h.body := by
  obtain ⟨f,k⟩ := a.clear hc one taper cot h
  intro s e
  have small : SixSmall h.table := (a.fine c v).six h
  exact k.load small.near e

theorem Range.load (a : Range d) (hc : 0 < c) (one : c ≤ 1/4096)
    (taper : ((build c v d).taper:ℝ) ≤ 1/100) (cot : (d.cot:ℝ) ≤ 9/10)
    (h : (build c v d).planes.Positive) :
    Route.Free (register v) h.body.motion.Strict Route.read := by
  obtain ⟨f,k⟩ := a.clear hc one taper cot h
  exact Route.free_of_sky _ k rfl rfl (a.sky hc one taper cot h)

end
end Bloom.Plan.EmitPlane.Instrument
