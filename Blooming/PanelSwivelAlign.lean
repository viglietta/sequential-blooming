import Blooming.PanelSwivelChannel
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

open Realize (mag_nn mag_add mag_sub)
variable {j : Flag} {y : V}

def meet (x : Sample) (r : stages x.input) := advance (speed x .C) (-preload x r)
def instant (x : Sample) (r : stages x.input) (j : Flag) (d : ℝ) :=
  dial (meet x r) (speed x j) d

theorem meet_range (u : Control x z K) :
    1/50 ≤ meet x r ∧ meet x r ≤ speed x .C :=
  ⟨(back u.middle (enterLoad u)).1,(back u.middle (enterLoad u)).2.1⟩

theorem Control.payload (u : Control x z K) (m : Dock.Launch x r i) (p : V) :
    prefixQ x (center x r) p = Release.twist (head x) (speed x .C) (feed x p) := by
  have e := Trend.view m.seated p
  change prefixQ x (center x r) p =
    ((Finish.body x).hinge (x.specimen.index .C)).act 1 (feed x p) at e
  rw [e,aroundC u.order,one_mul]
  rfl

variable (u : Control x z K) (m : Dock.Launch x r i) (w : Channel x r i j y)
include u w
theorem Channel.room : 0 < speed x j ∧ meet x r ≤ speed x j := by
  have t := meet_range (r:=r) u
  rcases w.mode with rfl|rfl
  · constructor <;> linarith only [t,u.middle,u.large]
  exact ⟨by linarith only [u.middle],t.2⟩

theorem Channel.travel {d : ℝ} (b : |d| ≤ 1/1000)
    (h : 0 ≤ advance (meet x r) d ∧ advance (meet x r) d ≤ speed x j) (p : V) :
    prefixQ x (time.sweep r i (instant x r j d)) p =
      Release.twist y d (prefixQ x (time.sweep r i (instant x r j 0)) p) := by
  have v := meet_range (r:=r) u
  have a := w.room u
  have n : 0 < 1-meet x r*d := den
    (by rw [abs_le];constructor <;> linarith only [v,u.middle]) (by linarith only [b])
  have f : 0 ≤ advance (meet x r) 0 ∧ advance (meet x r) 0 ≤ speed x j :=
    by rw [flat];exact ⟨by linarith only [v],a.2⟩
  rw [w.trajectory,w.trajectory,instant,instant,dial_val a.1 h,dial_val a.1 f,flat,
    compose_twist _ _ _ n.ne']
  rfl

include m
theorem Channel.initial :
    ∃ v, mag v + 2*mag y ≤ 16*K*(τ z x.input)^6 ∧
      ∀ q, prefixQ x (time.sweep r i (instant x r j 0)) q =
        prefixQ x (center x r) q + v := by
  have e := meet_range (r:=r) u
  have p := enterLoad (r:=r) u
  have n : 0 < 1 - preload x r * meet x r := den
    (by rw [abs_le];constructor <;> linarith only [p])
    (by rw [abs_le];constructor <;> linarith only [e,u.middle])
  obtain ⟨v,l,b⟩ := discrepancy (y:=right x) (z:=y) (k:=head x) n.ne'
    (aligned_val u.middle p)
  have j₀ := mag_nn (left x)
  have j₁ := mag_nn (right x)
  have j₂ := mag_nn (head x)
  have f : 0 ≤ advance (meet x r) 0 ∧ advance (meet x r) 0 ≤ speed x j := by
    rw [flat];exact ⟨by linarith only [e],(w.room u).2⟩
  have equal (q : V) : prefixQ x (time.sweep r i (instant x r j 0)) q =
      prefixQ x (center x r) q + v := by
    rw [w.trajectory,instant,dial_val (w.room u).1 f,flat,u.payload m]
    exact b (feed x q)
  have t := u.pivots
  unfold budget at t
  exact ⟨v,by linarith only [j₀,j₁,j₂,l,w.size,t],equal⟩

omit u w m in
theorem translated {d : ℝ} {a b v : V} (h : a = b+v) :
    Release.twist y d a = turn pole d b + Release.twist y d v := by
  rw [h,tilt,turn_plus,tilt,add_assoc]

theorem Channel.matching :
    Dock.Match x r i z (16*K) (instant x r j 0) := by
  obtain ⟨v,hv,equal⟩ := w.initial u m
  constructor
  · obtain ⟨a,b,c⟩ := small_comp (z:=v) (le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (mag_nn y))) hv)
    exact ⟨v,a,b,c,equal⟩
  intro d hd dd
  have e := meet_range (r:=r) u
  have q := dd.trans (small_range u.fine x.input).2
  have a := advance_prior e.1 (e.2.trans u.middle.2) (w.room u).2 hd q
  have f := w.travel u (d:= -d) (by rw [abs_neg,abs_of_nonneg hd];exact q) a
  obtain ⟨a,b,c⟩ := small_comp ((twist_mag y (-d) v).trans hv)
  refine ⟨instant x r j (-d),Release.twist y (-d) v,a,b,c,fun q => ?_⟩
  exact (f q).trans (translated (equal q))

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
