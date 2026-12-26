import Blooming.PanelSwivelProbe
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

open Trace (Compute)
variable {j : Flag}
abbrev opens (x : Sample) (r : stages x.input) (i : Fin (dim x)) (j : Flag) :=
  Trace.Opens (Angular.Sense.flags x.input r) (Angular.Sense.flags x.input (Bloom.toggle r i)) j

theorem unchanged (b : opens x r i j) (t : Time) {k : Flag} (e : k ≠ j) :
    time.sweep r i t (x.specimen.index k) = time.rest r (x.specimen.index k) := by
  change time.sweep r i t (Angular.Sense.on x.input k) = _
  have a : Angular.Sense.on x.input k ≠ i := by rw [Dock.trigger b];simp [Angular.Sense.on,e]
  exact ite_eq_right a

theorem moving (b : opens x r i j) (t : Time) :
    time.sweep r i t (x.specimen.index j) = t := by
  change time.sweep r i t (Angular.Sense.on x.input j) = _
  rw [Dock.trigger b,Clock.sweep,ite_eq_left rfl,show r (Angular.Sense.on x.input j) = false from b.1]
  rfl

variable (h : Compute (Angular.Sense.flags x.input r)) (b : opens x r i j)
  (m : j = .P ∨ j = .R) (u : Control x z K)

include h b m
theorem departing (t : Time) (p : V) :
    prefixQ x (time.sweep r i t) p =
    ((Finish.body x).hinge (x.specimen.index j)).act t.val (prefixQ x (time.rest r) p) := by
  have e := (station_rest h).view
  have ev : Flag.V ≠ j := by rcases m with rfl|rfl <;> decide
  have eq : Flag.Q ≠ j := by rcases m with rfl|rfl <;> decide
  have ec : Flag.C ≠ j := by rcases m with rfl|rfl <;> decide
  have a := driveQ (x:=x) (u:=time.sweep r i t) (by rw [unchanged b t ev];exact e.2.2.1)
    (by rw [unchanged b t eq];exact e.2.2.2.2) p
  rw [a,drive,drive,drive,unchanged b t ec,e.2.2.2.1,
    show prefixQ x (time.rest r) p = _ from Trend.view e p]
  rcases m with rfl|rfl
  · rw [moving b,unchanged b t (k:=.R) (by decide),e.2.1,Hinge.initial];rfl
  rw [moving b,unchanged b t (k:=.P) (by decide),e.1,Hinge.initial];rfl

include u
theorem departure (cert : Certified x z (16*K)) (f : Fine z (allowance z)) :
    ∃ v : Dock.Outgoing x r i f, v.scan.w 0 = time.start := by
  have t := u.pivots
  have p := Realize.mag_nn (left x)
  have q := Realize.mag_nn (right x)
  have a := Realize.mag_nn (head x)
  have e : 0 ≤ K := by
    by_contra! b
    have v := mul_neg_of_neg_of_pos b (pow_pos (u.fine.tiny x.input).pos 6)
    unfold budget at t
    linarith only [v,t,p,q,a]
  have k : 0 < speed x j ∧ span z x ≤ speed x j ∧
      ∃ y, Turns x j y ∧ mag y ≤ budget z (16*K) x := by
    unfold budget at t ⊢
    rcases m with rfl|rfl
    · exact ⟨zero_lt_one.trans u.large, (span_range f x).2.trans
        ((small_range f x.input).1.trans (by linarith only [u.large])),
        _,aroundP u.order,by linarith only [p,q,a,t]⟩
    exact ⟨u.tiny.1,u.small.1,_,aroundR u.order,by linarith only [p,q,a,t]⟩
  obtain ⟨w,l,y,n,d⟩ := k
  let path := fun s => dial 0 (speed x j) (after z x s)
  have zeroT : path 0 = time.start := by
    have c : after z x 0 = 0 := by rw [after,phase_start];exact zero_mul _
    unfold path
    rw [c,dial,zero,zero_div,phase_start]
  have step : Slide x z (16*K) r i y time.start path (after z x) := by
    refine ⟨?_,d,dial_cont _ _ (phase_cont.mul continuous_const) (by simp),?_,?_,?_⟩
    · rw [time.initial]
      exact (Dock.observed _ _ _ (station_rest h) (by positivity)).nearby
    · intro s
      exact (unchanged b (path s) (k:=.B) (by rcases m with rfl|rfl <;> decide)).trans
        (station_rest h).top
    · intro s
      rw [abs_of_nonneg (after_bound f x s).1]
      exact (after_bound f x s).2.trans (span_range f x).2
    intro s k
    apply follows (by rcases m with rfl|rfl <;> decide : j ≠ .guard) (Dock.trigger b)
    intro p
    rw [departing h b m,time.initial,n]
    have z₀ := after_bound f x s
    have d₀ : (path s).val * speed x j = after z x s :=
      (dial_val w (by rw [zero];exact ⟨z₀.1,z₀.2.trans l⟩)).trans (zero _)
    rw [d₀];rfl
  exact ⟨step.leave f cert zeroT,zeroT⟩

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
