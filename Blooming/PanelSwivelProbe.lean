import Blooming.PanelSwivelSlide
namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

open Dock (prefixQ center Aligned Offset)
open Release (twist)
open Scale (nu)
open Set
variable {z : ℚ} {K : ℝ} {r : stages x.input} {i : Fin (dim x)}

open Angular.Sense.Local (viewed UpperSite22 Scan22)
open Cert.Ref.Tangent (Y tip)
open Release (normalB)
open Trend (refAt)
open Realize (tend_dot)
variable {s : ∀ i, Fin (dim (X i)) → Time} {y : α → V}
variable (g : Trend ℱ c X truth)

namespace Slide
variable {v : V} {s₀ : Time} {t : ℝ → Time}
variable (f : Fine z (allowance z)) (cert : Certified x z K)

def leave (w : Slide x z K r i v s₀ t (after z x)) (start : t 0 = s₀) :
    Dock.Outgoing x r i f := by
  let p := viewed x (time.sweep r i s₀) 4-v
  have h := w.good cert
  refine ⟨w.scan cert,Sum.inl ⟨after z x,da p,db p,dj p,dk p,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · unfold after
    rw [phase_val ⟨zero_le_one,le_rfl⟩,one_mul]
    exact le_rfl
  · exact fun u _ => ⟨(after_bound f x u).1,(after_bound f x u).2.trans (span_range f x).2⟩
  · norm_num;exact h.fast
  · exact (abs_le.mp h.moderate).1
  · exact (abs_le.mp h.rate).1
  · exact (abs_le.mp h.curvature).1
  · intro u _
    change Angular.Sense.Local.height x (Trial.base z x.input) (time.sweep r i (t u)) 4 -
      Angular.Sense.Local.height x (Trial.base z x.input) (time.sweep r i (t 0)) 4 = _
    rw [start]
    exact (measured (w.turn u 4) _).1
  intro u _
  change Angular.Sense.Local.shade x (Trial.base z x.input) (time.sweep r i (t u)) 4 -
    Angular.Sense.Local.shade x (Trial.base z x.input) (time.sweep r i (t 0)) 4 = _
  rw [start]
  exact (measured (w.turn u 4) _).2

theorem reverse_q (a b x : ℝ) : -(numerator a b (-x) / (1+(-x)^2)) =
    numerator a (-b) x / (1+x^2) := by unfold numerator;ring
theorem reverse_g (a b x : ℝ) : numerator a b (-x) / (1+(-x)^2) =
    numerator (-a) b x / (1+x^2) := by unfold numerator;ring

def enter (w : Slide x z K r i v s₀ t (prior z x)) (stop : t 1 = s₀)
    (a : Dock.Match x r i z K s₀) : Dock.Incoming x r i f K := by
  let p := viewed x (time.sweep r i s₀) 4-v
  have h := w.good cert
  refine ⟨w.scan cert,?_,⟨fun u => -prior z x (1-u),da p,-db p,-dj p,dk p,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · change Dock.Match x r i z K (t 1)
    rwa [stop]
  · simp only [prior,sub_sub_cancel,phase_val (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),
      one_mul,neg_neg,le_refl]
  · exact fun u _ => prior_bound f x (1-u)
  · norm_num;exact h.fast
  · exact neg_le_neg (abs_le.mp h.moderate).2
  · exact neg_le_neg (abs_le.mp h.rate).2
  · exact (abs_le.mp h.curvature).1
  · intro u _
    change Angular.Sense.Local.height x (Trial.base z x.input) (time.sweep r i (t 1)) 4 -
      Angular.Sense.Local.height x (Trial.base z x.input) (time.sweep r i (t (1-u))) 4 = _
    rw [stop,←neg_sub,(measured (w.turn (1-u) 4) _).1,←reverse_q,neg_neg]
  · intro u _
    change Angular.Sense.Local.shade x (Trial.base z x.input) (time.sweep r i (t (1-u))) 4 -
      Angular.Sense.Local.shade x (Trial.base z x.input) (time.sweep r i (t 1)) 4 = _
    rw [stop,(measured (w.turn (1-u) 4) _).2,←reverse_g,neg_neg]
  · exact h.slow
  exact (neg_le_neg (abs_le.mp h.moderate).1).trans_eq (neg_neg _)
end Slide

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
