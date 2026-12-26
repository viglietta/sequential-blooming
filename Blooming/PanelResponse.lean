import Blooming.PanelEquation
import Blooming.PanelFlights

namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Spatial Spatial.Panel
variable {v : Fixed} {c : ℚ} {p : Probe}
open Fan.Gauge
variable {b : Seed (size v)}

theorem coefficients (t : Fan.Ordered b) (eq : ∀ i, b.item i = ridge c p ⟨v,i⟩)
    (s : Fin (size v+16) → Time) (r d : ℝ) :
    rawReading s t.frame r d (size v) = response c v p (remaining (v:=v) s) r d := by
  let w := fun i => (1-(s (hinge i)).val) * (t.frame.β i * (d - t.frame.D r i))
  have e := takeSum w (size v) le_rfl
  rw [List.take_of_length_le (List.length_finRange (n:=size v)).le] at e
  refine e.symm.trans ?_
  apply total_congr
  intro i
  simp only [w,Fan.Ordered.frame,eq,jump,remaining]
  ring

theorem response_plane (hc : 0 < c) (one : c ≤ 1/4096) (t : Triangle p)
    (eq : ∀ i, b.item i = ridge c p ⟨v,i⟩) (e : b.t = step c v)
    (o : Fan.Profile v b) (l : Fan.Fine b) (u : b.planes.Positive) :
    Signal c v p o.window.axes u.body := by
  have ord := true_order hc (one.trans (by norm_num)) t eq o l
  have cert := (o.window.fit o.ordered).graph o.window.sound o.window.positive
  obtain ⟨_,d,w,_⟩ := l.bounds o.window
  intro s x hx a b₀
  obtain ⟨y,g,f⟩ := measured ord.exact (o.adjustment l ord) cert u.signs s
    ⟨d.1,d.2.trans (by norm_num)⟩ ⟨w.1,w.2.trans (by norm_num)⟩ hx a b₀
  have h : Scale.kappa (b.t:ℝ)^2 = (τ c v)^6 := by
    rw [e,Scale.kappa,←pow_mul]
  rw [coefficients o.ordered eq,h,e] at f
  refine ⟨y,g,f.1,f.2.1,?_⟩
  rw [sub_add]
  exact f.2.2

theorem generated_signal {x : Plan.MeshCert.Sample} (hc : 0 < c) (one : c ≤ 1/4096)
    (e : x.seed = Forge.output c x.input) :
    Signal c x.input (Reference.triangle (digits c x.input)) x.axes x.specimen.body := by
  have h := Forge.range c x.input (Forge.command c x.input)
  have l : Fan.Fine x.seed := by rw [e]; exact h.fine c x.input
  exact response_plane hc one (Reference.triangle_ok _)
    (fun i => by rw [e]; rfl) (by rw [e];rfl) x.profile l x.valid

end
end Bloom.Angular.Sense
