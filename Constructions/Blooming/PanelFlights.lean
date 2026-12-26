import Blooming.PanelSky
import Blooming.EmitPlaneLift

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref (bounds)
open Spatial
open MeshCert (Sample)
open Filter Topology
noncomputable section
variable {c : ℚ} {v : Fixed}

def Launch (x : MeshCert.Sample) :=
    Panel.Strip.SixSmall x.specimen.table ∧
    (∃ a : Panel.Strip x.specimen.body, a.OpenSide) ∧
    (∃ a : Panel.Strip x.specimen.body, a.Clearance) ∧
    Route.Sky (register x.input) Route.read x.specimen.body

theorem launch_aligned (p : 0 < c) (l : c ≤ 1/4096) (x : MeshCert.Sample)
    (d : Setup) (t : ℚ) (b : Near d.u) (a : Angle t) (q : Triangle d.triangle)
    (e : x.seed = build c x.input (align c x.input d t)) : Launch x := by
  obtain ⟨v,u,g,h⟩ := x
  change u = build c v (align c v d t) at e
  subst u
  have r := align_range c v b a q
  obtain ⟨m,n⟩ := align_taper p l v b a
  exact ⟨(r.fine c v).six h,align_shelter (v:=v) p l b a q h,
    r.clear p l m n h,r.sky p l m n h⟩

def Ready (c : ℚ) (v : Fixed) (u : Seed (size v)) :=
  ∃ (d : Setup) (t : ℚ), Near d.u ∧ Angle t ∧ Triangle d.triangle ∧
    u = build c v (align c v d t)

theorem prepare (c : ℚ) (v : Fixed) (m : Nat) (y : Reference.RPoint)
    (b : Cert.Brackets bounds (Reference.cast y)) :
    Ready c v (build c v (Blend.fit c v (parameters m y) (y .y) (y .h))) := by
  have u : Near (y .u) := by
    have h := b Cert.Ref.Param.u
    norm_num [Cert.Box.Holds,bounds,Cert.Ref.centerTick,Cert.grid,Reference.cast] at h
    unfold Near
    constructor <;> linarith only [h]
  exact ⟨Blend.applyTo c v (parameters m y) (y .y),y .h,u,
    angle_box b (by simp [Reference.cast]), Reference.triangle_ok _,rfl⟩

theorem output_ready (c : ℚ) (v : Fixed) : Ready c v (output c v) :=
  prepare c v (digits c v) _ (inside c v (command c v))

theorem launch (p : 0 < c) (l : c ≤ 1/4096) (x : MeshCert.Sample) (e : x.seed = output c x.input) :
    Launch x := by
  have u := output_ready c x.input
  rw [← e] at u
  obtain ⟨d,t,b,a,q,w⟩ := u
  exact launch_aligned p l x d t b a q w

def Flights (x : MeshCert.Sample) :=
  Launch x ∧ Route.Sky (register x.input) Route.release x.specimen.body

theorem flights : Uniform Flights := by
  obtain ⟨b,p,q,t⟩ := lift_samples
    (fun x => Panel.Strip.SixSmall x.specimen.table →
      (∃ a : Panel.Strip x.specimen.body, a.OpenSide) →
      Route.Sky (register x.input) Route.release x.specimen.body)
    (fun _ _ a h => h.sky a)
  refine ⟨b,p,q,fun c pc lc x e => ?_⟩
  have u := launch pc (lc.trans (q.trans limit_le)) x e
  exact ⟨u,t c pc lc x e u.1 u.2.1⟩

theorem Flights.free {x : MeshCert.Sample} (h : Flights x) :
    Route.Free (register x.input) x.specimen.body.motion.Strict Route.read ∧
      Route.Free (register x.input) x.specimen.body.motion.Strict Route.release := by
  obtain ⟨_,a⟩ := h.1.2.2.1
  exact ⟨Route.free_of_sky _ a rfl rfl h.1.2.2.2,Route.free_of_sky _ a rfl rfl h.2⟩

end
end Bloom.Plan.EmitPlane.Instrument.Forge
