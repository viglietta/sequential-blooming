import Blooming.CornerStartCheck
import Blooming.CornerStartControl
import Blooming.CornerLegacy

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

variable {x : Sample}
open Angular.Fan (normal endNormal)

open Cert.Ref (bounds node O stop Kc)
open Cert.Ref.Panel (pt U eval relative)
open Realize (tend_dot tend_cross arm smallTurn cotan)

theorem Dual.stable {f g : α → V} {a b : V} (d : Dual a b)
    (h : Tendsto f ℱ (𝓝 a)) (k : Tendsto g ℱ (𝓝 b)) :
    ∀ᶠ i in ℱ, Dual (f i) (g i) := by
  have const (x : V) : Tendsto (fun _ => x) ℱ (𝓝 x) := tendsto_const_nhds
  have t := tend_dot h (const (cross H z))
  have u := tend_dot k (const (cross H z))
  have p := tend_dot k (tend_cross (const z) h)
  have q := tend_dot k (tend_cross h (const H))
  have l := p.sub (t.mul (tend_dot k (const (dir z + H))))
  filter_upwards [t.eventually (lt_mem_nhds d.pos),u.eventually (lt_mem_nhds d.front),
    p.eventually (gt_mem_nhds d.below),q.eventually (gt_mem_nhds d.left),
    l.eventually (lt_mem_nhds (sub_pos.mpr d.lift))] with i ht hu hp hq hl
  exact ⟨ht,hu,hp,hq,sub_pos.mp hl⟩

theorem tend_u (g : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    Tendsto (fun i => u (X i)) ℱ (𝓝 (arm v)) := by
  have e := (g.align.dual box).1.add (g.taper.smul (tend_cross g.align.radial g.align.height))
  rw [zero_smul,add_zero] at e
  apply e.congr'
  apply Eventually.of_forall
  intro i
  change cross (d (X i)) (s (X i)) + eps (X i) • cross (r (X i)) (s (X i)) = _
  ext <;> simp [u,p,w,cross] <;> ring

theorem magnitude {f : α → V} {a : V} (h : Tendsto f ℱ (𝓝 a)) :
    Tendsto (fun i => mag (f i)) ℱ (𝓝 (mag a)) := (tend_dot h h).sqrt

set_option maxHeartbeats 1000000 in
theorem control (g : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Control (X i) := by
  have b := (g.legacy box).corners
  have a := tend_u g box
  have q := magnitude (a.sub g.align.radial)
  rw [sub_self,Realize.mag_zero] at q
  have j := magnitude (b 14 (by decide))
  have k := Sample.strip.tail box b g.time
  have e := (reference_dual box).stable g.align.height a
  obtain ⟨p,t,h,r,c⟩ := reference_control box
  have z₀ : Tendsto (fun _ => z) ℱ (𝓝 z) := tendsto_const_nhds
  filter_upwards [b.bounded box, e,
    g.taper.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10000)),
    g.cot.eventually (lt_mem_nhds c),
    g.kappa.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4096)),
    k.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/15001)),
    q.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    j.eventually (gt_mem_nhds r),
    (tend_dot z₀ g.align.radial).eventually (gt_mem_nhds p),
    (tend_dot z₀ g.align.depth).eventually (gt_mem_nhds t),
    (tend_dot z₀ g.align.height).eventually (lt_mem_nhds h)]
    with i rad dual seam acute step travel close anchor radial depth height
  exact ⟨⟨seam.le,acute.le,step.le⟩,rad,travel.le,dual,radial,depth,height,close.le,anchor.le⟩

end Start
end
end Bloom.Plan.MeshCert
