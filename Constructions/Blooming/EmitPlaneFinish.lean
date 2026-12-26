import Blooming.EmitPlanePass
import Blooming.CornerStart

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact Compact.Emit Angular Spatial Pattern
open MeshCert.Contact (Four Reduced)
open MeshCert.Accuracy (Trend)
open Filter Topology
noncomputable section

abbrev StartOK (x : MeshCert.Sample) :=
  let t := register x.input
  Route.Turns t x.valid.body.motion.Strict (Route.foldedBits t) Route.first Route.pre

abbrev FinalOK (x : MeshCert.Sample) :=
  let t := register x.input
  Route.Turns t x.valid.body.motion.Strict (Route.flatBits t) Route.release Route.post

abbrev EntryOK (x : MeshCert.Sample) :=
  let t := register x.input
  ∀ y, Logic.Entry t y → Route.Turns t x.valid.body.motion.Strict y Route.read Route.arrive

abbrev ExitOK (x : MeshCert.Sample) :=
  let t := register x.input
  ∀ y, Logic.Exit t y → Route.Turns t x.valid.body.motion.Strict y Route.work Route.depart

def Evidence (x : MeshCert.Sample) :=
  ∃ r f, Reading.Evidence (register x.input) r x.valid.body.motion.Weak f

variable {x : MeshCert.Sample}

theorem start_ok : Uniform StartOK :=
  lift_samples _ fun _ _ hx s => s.start hx

theorem assemble (w : Reduced x) (g : Flights x)
    (start : StartOK x) (go : EntryOK x) (exit : ExitOK x) (stop : FinalOK x)
    (data : Through x) (app : Approach x) (rel : Continue x) (a : Evidence x) :
    Checked x := by
  obtain ⟨_,m⟩ := g.1.2.2.1
  have fw := Route.from_sky (register x.input) m start g.1.2.2.2 go exit g.2 stop (through w data)
  obtain ⟨r,f,b⟩ := a
  exact ⟨⟨fw,r,f,b,paused w g fw app rel⟩⟩

def Stable (P : MeshCert.Sample → Prop) :=
  ∀ {c : ℕ → ℚ} {X : ℕ → MeshCert.Sample}, Trend atTop c X Reference.truth →
    ∀ᶠ i in atTop, P (X i)

theorem Stable.uniform {P} (s : Stable P) : Uniform P :=
  lift_trend (fun _ => P) fun _ _ h => s h

theorem Uniform.stable {P} (u : Uniform P) : Stable P := fun h => u.eventual h

theorem complete_trend (go : Stable EntryOK) (exit : Stable ExitOK) (stop : Stable FinalOK)
    (data : Stable Through) (app : Stable Approach) (rel : Stable Continue) (a : Stable Evidence) :
    Angular.Goal ∧ Target.Goal := by
  apply complete_uniform
  apply Stable.uniform
  intro c X g
  filter_upwards [four.eventual g,flights.eventual g,start_ok.eventual g,go g,exit g,stop g,
    data g,app g,rel g,a g] with i q w s m n k h t v u
  exact assemble q w s m n k h t v u

end
end Bloom.Plan.EmitPlane.Instrument.Forge
