import Blooming.PanelSwivelDial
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
open Angular.Sense.Local (body)
open Angular.Sense (flags)
def preload (x : Sample) (r : stages x.input) :=
  if Angular.Sense.flags x.input r .R then speed x .R else 0

def feed (x : Sample) (p : V) :=
  ((Finish.body x).hinge (x.specimen.index .Q)).act 1 p

def drive (x : Sample) (u : Fin (dim x) → Time) (j : Flag) (p : V) :=
  ((Finish.body x).hinge (x.specimen.index j)).act (u (x.specimen.index j)).val p

theorem driveQ {u : Fin (dim x) → Time} (v : (u (x.specimen.index .V)).val = 0)
    (q : (u (x.specimen.index .Q)).val = 1) (p : V) :
    prefixQ x u p = drive x u .P (drive x u .R (drive x u .C (feed x p))) := by
  let z := fun j => (u (x.specimen.index j)).val
  have e := x.specimen.on_route u z (fun _ => rfl) .Q (by decide) p
  have r : z .V = 0 := v
  have s : z .Q = 1 := q
  simp only [Realize.Data.follow,Pattern.fixedRoute,List.foldr_cons,List.foldr_nil,
    Realize.Data.actual,r,s,Hinge.initial] at e
  exact e

theorem enterLoad (u : Control x z K) : 0 ≤ preload x r ∧ preload x r ≤ 1/1000 := by
  unfold preload
  split
  · exact ⟨u.tiny.1.le,u.tiny.2⟩
  exact ⟨le_rfl,by norm_num⟩

structure Channel (x : Sample) (r : stages x.input) (i : Fin (dim x)) (j : Flag) (y : V) : Prop where
  legal : i = x.specimen.index j
  mode : j = .P ∨ j = .C
  size : mag y ≤ mag (left x) + 2*mag (right x) + mag (head x)
  trajectory : ∀ t p, prefixQ x (time.sweep r i t) p =
    Release.twist y (t.val * speed x j) (Release.twist (right x) (preload x r) (feed x p))

theorem channel (u : Control x z K) (m : Dock.Launch x r i) :
    ∃ j y, Channel x r i j y := by
  have hp := (Trace.locked m.prep.1.1 m.prep.1.2).2.2
  have h (t : Time) (p : V) := driveQ (x:=x) (u:=time.sweep r i t)
    (by rw [m.flag_value t (by decide) (by decide),m.prep.2.2]; rfl)
    (by rw [m.flag_value t (by decide) (by decide),m.q]; rfl) p
  have a (t : Time) (p : V) : drive x (time.sweep r i t) .R p =
      Release.twist (right x) (preload x r) p := by
    rw [drive,aroundR u.order,m.flag_value t (by decide) (by decide)]
    unfold preload
    split
    · change _ + turn _ (1*_) _ = _
      rw [one_mul];rfl
    change _ + turn _ (0*_) _ = _
    rw [zero_mul];rfl
  have l := mag_nn (left x)
  have b := mag_nn (right x)
  have d := mag_nn (head x)
  rcases m.trigger_is with e|e
  · refine ⟨.C,Release.twist (right x) (preload x r) (head x),
      e,.inr rfl,(twist_mag ..).trans (by linarith only [l]),?_⟩
    intro t p
    have f : time.sweep r i t (x.specimen.index .P) = time.start := by
      rw [e];change time.sweep _ (Angular.Sense.on _ .C) _ (Angular.Sense.on _ .P) = _
      have neq : Angular.Sense.on x.input .P ≠ Angular.Sense.on x.input .C := by
        simp [Angular.Sense.on]
      rw [Clock.sweep,ite_eq_right neq]
      change (if Angular.Sense.flags x.input r .P then time.finish else time.start) = _
      rw [hp];rfl
    have t₀ : time.sweep r i t (x.specimen.index .C) = t := by
      change time.sweep r i t (Angular.Sense.on x.input .C) = t
      rw [e,Clock.sweep,ite_eq_left rfl,show r (Angular.Sense.on x.input .C) = false from m.prep.2.1];rfl
    rw [h,a,drive,f,show time.start.val = (0:ℝ) from rfl,Hinge.initial,drive,t₀,aroundC u.order]
    have z : 0 ≤ speed x .C := by linarith only [u.middle]
    have g := den (a:=t.val*speed x .C) (b:=preload x r)
      (by rw [abs_le];constructor <;> linarith only [mul_nonneg t.property.1 z,mul_le_mul t.property.2 u.middle.2 z zero_le_one])
      (by rw [abs_le];constructor <;> linarith only [enterLoad (r:=r) u])
    exact swap_twist _ _ _ _ g.ne' _
  refine ⟨.P,left x,e,.inl rfl,by linarith only [b,d],?_⟩
  intro t p
  have f : time.sweep r i t (x.specimen.index .C) = time.start := by
    rw [e];change time.sweep _ (Angular.Sense.on _ .P) _ (Angular.Sense.on _ .C) = _
    have neq : Angular.Sense.on x.input .C ≠ Angular.Sense.on x.input .P := by
      simp [Angular.Sense.on]
    rw [Clock.sweep,ite_eq_right neq]
    change (if Angular.Sense.flags x.input r .C then time.finish else time.start) = _
    rw [m.prep.2.1];rfl
  have t₀ : time.sweep r i t (x.specimen.index .P) = t := by
      change time.sweep r i t (Angular.Sense.on x.input .P) = t
      rw [e,Clock.sweep,ite_eq_left rfl,show r (Angular.Sense.on x.input .P) = false from hp];rfl
  rw [h,a,drive,t₀,aroundP u.order,drive,f,show time.start.val = (0:ℝ) from rfl,Hinge.initial]
  rfl

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
