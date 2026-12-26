import Blooming.PanelSwivelComplete
import Blooming.EmitPlaneExitSafe
import Blooming.CornerApproachTargets
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Motion
open Release (carried delta)
open Swivel (pole speed drive feed)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

open Spatial.Solid (put)
open Finish.Chain (idxP idxR R P Order)
open Pattern (number)
variable {x : Sample} {s : Fin (dim x) → Time}

def run (x : Sample) (s : Fin (dim x) → Time) (t : Time) := put s (x.specimen.index .C) t

def offset (x : Sample) (t : Time) :=
  (1-t.val)*speed x .C / (1+speed x .C*(t.val*speed x .C))

theorem span {z : ℚ} {K : ℝ} (u : Swivel.Control x z K) (t : Time) :
    0 ≤ offset x t ∧ offset x t ≤ 1/20 := by
  have h : 0 ≤ speed x .C := by linarith only [u.middle]
  have ht := t.property.1
  have hl := sub_nonneg.mpr t.property.2
  have hp := mul_nonneg h (mul_nonneg ht h)
  unfold offset
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [hp,mul_nonneg ht h,u.middle.2]

theorem arc (a b : ℝ) (h : 0 ≤ b) (k : b ≤ 1) (y p : V) :
    Release.twist y (b*a) p =
      Release.twist y (-((1-b)*a/(1+a*(b*a)))) (Release.twist y a p) := by
  have q : 0 < 1+a*(b*a) := by nlinarith [mul_nonneg h (sq_nonneg a)]
  have q' : 0 < 1-a*(-((1-b)*a/(1+a*(b*a)))) := by
    rw [mul_neg,sub_neg_eq_add,← mul_div_assoc,show a*((1-b)*a) = (1-b)*a^2 by ring]
    have := sub_nonneg.mpr k
    positivity
  rw [Swivel.compose_twist _ _ _ q'.ne']
  congr 1
  apply (eq_div_iff q'.ne').mpr
  field_simp
  ring

theorem rotate (h : Working x s) (o : Order x) (t : Time) (p : V) :
    viewW x (run x s t) p = Release.twist (Swivel.head x) (-offset x t) (viewW x s p) := by
  have e (u : Fin (dim x) → Time) : viewW x u p =
      Dock.prefixQ x u (Trend.carry x u p) :=
    ((body x).common u (wall x.input) (origin x.input) p).symm
  have f (j : Trace.Flag) (b : j ≠ .C) : run x s t (x.specimen.index j) = s (x.specimen.index j) := by
    unfold run put
    apply ite_eq_right
    intro he
    apply b
    exact Sum.inl.inj (Pattern.idx_eq.mp he)
  obtain ⟨a,b,l,m,n⟩ := h.viewing
  rw [e,e,Swivel.driveQ (by rw [f .V (by decide),l]) (by rw [f .Q (by decide),n]),
    Swivel.driveQ l n]
  simp only [drive,f .P (by decide),f .R (by decide),a,b,m,Hinge.initial]
  have d : run x s t (x.specimen.index .C) = t := by unfold run put; exact ite_eq_left rfl
  rw [d,Swivel.aroundC o,Swivel.aroundC o,one_mul,run,Swivel.carry_free (by decide)]
  exact arc _ t.val t.property.1 t.property.2 _ _

theorem fixed (s : Fin (dim x) → Time) (t : Time) (k : ℕ) :
    ptA x (run x s t) k = ptA x s k := by
  have e : x.specimen.index .C ∉ (body x).tree.path (A x) := by
    change x.specimen.index .C ∉ x.specimen.body.tree.path (number (Pattern.label .a))
    rw [x.specimen.table.fixed,Pattern.tree_path]
    simp [Pattern.route,Pattern.fixedRoute,Realize.Data.index]
  exact outside s _ e _ t

theorem high (h : Working x s) (t : Time) :
    run x s t (Contact.high x) = time.finish := by
  have e : Contact.high x ≠ x.specimen.index .C := by
    simp [Contact.high,Realize.Data.index]
  simp only [run,put]
  split
  · contradiction
  exact h .B

theorem approach_gap (h : Working x s) (o : Order x) (t : Time) (k : ℕ) :
    let n := moveAxis x s (wallNormal x)
    let a := ptA x s k - Swivel.head x
    Contact.signedA x (run x s t) k - Contact.signedA x s k =
      delta (-offset x t) (dot (cross pole n) a) (dot (cross pole (cross pole n)) a) := by
  have e : moveAxis x (run x s t) (wallNormal x) =
      turn pole (-offset x t) (moveAxis x s (wallNormal x)) := by
    rw [moveAxis,rotate h o,rotate h o,Release.twist,Release.twist,add_sub_add_left_eq_sub,
      turn_diff,sub_sub_sub_cancel_right]
    rfl
  change sgA x (run x s t) k - sgA x s k = _
  change (dot (wallNormal x) (rawA x (run x s t) k) - wallOffset x) -
    (dot (wallNormal x) (rawA x s k) - wallOffset x) = _
  rw [position,position,e,fixed,rotate h o,carried,sub_sub_sub_cancel_right,add_sub_cancel_left]

end Motion
end
end Bloom.Plan.MeshCert.Accuracy
