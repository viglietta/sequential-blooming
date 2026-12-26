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

variable {j : Flag} {v : V}
variable (u : Control x z K) (m : Dock.Launch x r i) (w : Channel x r i j v)

open Realize (mag_nn)

include u w m
theorem Channel.slide {f : ℝ → ℝ} (d : Continuous f)
    (e : ∀ t, |f t| ≤ Angular.Sense.travel z x.input)
    (r₀ : ∀ t, 0 ≤ advance (meet x r) (f t) ∧ advance (meet x r) (f t) ≤ speed x j) :
    Slide x z (16*K) r i v (instant x r j 0) (fun t => instant x r j (f t)) f := by
  have a := meet_range (r:=r) u
  have b (t : ℝ) : |f t| ≤ 1/1000 :=
    (e t).trans ((small_range u.fine x.input).1.trans (by norm_num))
  refine ⟨(m.moving (w.matching u m).same).nearby,?_,dial_cont _ _ d ?_,
    fun l => (m.original _).2,e,?_⟩
  · have l := u.pivots
    unfold budget at l ⊢
    linarith only [l,w.size,mag_nn (left x),mag_nn (right x),mag_nn (head x)]
  · exact fun t => (den (by rw [abs_le];constructor <;> linarith only [a,u.middle])
      ((b t).trans (by norm_num))).ne'
  intro l k
  have q : j ≠ .guard := by rcases w.mode with rfl|rfl <;> decide
  exact follows q w.legal (w.travel u (b l) (r₀ l)) k

theorem Channel.enter :
    Slide x z (16*K) r i v (instant x r j 0) (fun t => instant x r j (prior z x t))
      (prior z x) := by
  have p := meet_range (r:=r) u
  refine w.slide u m ?_ ?_ ?_
  · exact ((phase_cont.comp (continuous_const.sub continuous_id)).mul continuous_const).neg
  · intro t
    have l := prior_bound u.fine x t
    rw [abs_of_nonpos (neg_nonneg.mp l.1)];exact l.2
  intro t
  have l := prior_bound u.fine x t
  have a := advance_prior p.1 (p.2.trans u.middle.2) (w.room u).2 l.1
    (l.2.trans ((small_range u.fine x.input).1.trans (by norm_num)))
  rwa [neg_neg] at a

theorem Channel.over (q : j = .P ∨ Angular.Sense.flags x.input r .R = true) :
    Slide x z (16*K) r i v (instant x r j 0) (fun t => instant x r j (after z x t))
      (after z x) := by
  have p := meet_range (r:=r) u
  have e := span_range u.fine x
  refine w.slide u m (phase_cont.mul continuous_const) ?_ ?_
  · intro t
    have l := after_bound u.fine x t
    rw [abs_of_nonneg l.1]
    exact l.2.trans e.2
  intro t
  have l := after_bound u.fine x t
  have y : after z x t ≤ 1/1000 := l.2.trans (e.2.trans
    ((small_range u.fine x.input).1.trans (by norm_num)))
  have s : 0 ≤ meet x r := by linarith only [p]
  rcases w.mode with rfl|rfl
  · exact advance_after s (p.2.trans u.middle.2) l.1 y (Or.inl u.large.le)
  have r₁ : preload x r = speed x .R := by rw [preload,ite_eq_left (q.resolve_left (by decide))]
  have q₁ : after z x t ≤ preload x r := by rw [r₁];exact l.2.trans u.small.1
  have b (d : ℝ) (hd : 0 ≤ d) (e : d ≤ 1/1000) : 0 < 1-meet x r*d :=
    den (by rw [abs_le];constructor <;> linarith only [p,u.middle])
      (by rw [abs_le];constructor <;> linarith only [hd,e])
  have c := enterLoad (r:=r) u
  exact ⟨div_nonneg (add_nonneg s l.1) (b _ l.1 y).le,
    (advance_mono q₁ (b _ l.1 y) (b _ c.1 c.2)).trans (back u.middle c).2.2.le⟩

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
