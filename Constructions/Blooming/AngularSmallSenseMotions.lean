import Blooming.AngularSmallSensePrior
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

namespace Dock
variable {r : stages x.input} {i : Fin (dim x)} {K : ℝ}
variable (m : Stock f x K)
include m

theorem enter (l : Launch x r i) (a : Angular.Sense.flags x.input r .guard = true)
    (u : Incoming x r i f K) :
    Nonempty (Enter f x.input (Angular.Sense.panel z x.input) (body x) r i
      (Angular.Sense.code x.input r)) := by
  have p := l.cap m.toStable a u.at_end.same
  have b : |u.scan.q 1| ≤ travel z x.input :=
    q_bound (graph x.input).bounds (p.decoded (Reference.triangle_ok _))
  have h := arc_start (q:=u.scan.q) u.arc u.upper u.moderate b
  obtain ⟨g,hq,hg⟩ := u.scan.geometry f m.large m.high h
  obtain ⟨s,t⟩ : ∃ s : Snap f x.input (Angular.Sense.panel z x.input) (body x) r i .entry
      (Angular.Sense.code x.input r) (g.q 1), s.g = g.g 1 := by
    rw [hq,hg]
    exact l.moment a m u.at_end
  refine ⟨⟨g,s,t,?_⟩⟩
  rw [hq,hg]
  exact u.arc

theorem leave (u : Outgoing x r i f)
    (p : TipData f x.input (Angular.Sense.panel z x.input)
      (fractions x.input (Angular.Sense.code x.input r)) (u.scan.q 0) (u.scan.g 0)) :
    Nonempty (Leave f x.input (Angular.Sense.panel z x.input) (body x) r i
      (Angular.Sense.code x.input r)) := by
  have b : |u.scan.q 0| ≤ travel z x.input :=
    q_bound (graph x.input).bounds (p.decoded (Reference.triangle_ok _))
  have h : ∀ w ∈ Set.Icc (0:ℝ) 1, -u.scan.q w ≤ sizeError z x.input (allowance z) := by
    rcases u.arc with a|a <;> exact arc_exit (q:=u.scan.q) a (by norm_num) b
  obtain ⟨g,hq,hg⟩ := u.scan.geometry f m.large m.high h
  refine ⟨⟨g,?_,?_⟩⟩
  · rw [hq,hg]
    exact p
  rw [hq,hg]
  exact u.arc

theorem samples (v : Visits x f K) :
    Samples f x.input (Angular.Sense.panel z x.input) (body x) (registerTip z x) := by
  constructor
  · intro r i d p b t q g
    obtain ⟨u⟩ := v.incoming r i p b t q g
    exact enter m ⟨b,t,q⟩ g u
  · intro r i d p b q g t
    obtain ⟨u,a⟩ := v.over r i p b q g t
    have l : Launch x r i := ⟨b,t.elim Or.inr (fun h => Or.inl h.1),q⟩
    exact leave m u (l.cap m.toStable g a)
  · intro r k
    exact ⟨_,m.toBench.recorded k⟩
  · intro r i d p b t
    obtain ⟨u,w⟩ := v.release r i p b t
    apply leave m u
    unfold Scan22.q Scan22.g Scan22.state
    erw [w,time.initial]
    exact m.toBench.recorded b
  · intro r i d _ b t
    exact m.toBench.trajectory b t
  intro r i d _ _ t _
  exact m.toBench.read t

end Dock
end
end Bloom.Plan.MeshCert.Accuracy
