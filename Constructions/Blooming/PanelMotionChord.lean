import Blooming.PanelMotionTest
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

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem initial_pass : Contact.remains.all (fun k =>
    Cert.Expr.positive bounds (-Cert.V.dot normal (panelPt k))) = true := by decide +kernel

def chords (a b d : ℝ) := 0 < 20*(-a) + b ∧ 0 < 401*(-a) + 40*b - 2*d

theorem actual {k : Nat} (h : k ∈ 23 :: Contact.remains) :
    let n := pt truth normal
    let p := pt truth (panelPt k)
    chords (dot n p) (dot (cross pole n) p) (dot (cross pole (cross pole n)) p) := by
  let n := pt truth normal
  let p := pt truth (panelPt k)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp samples_pass k h)
  have m := Cert.Expr.pos Cert.realRoot Reference.at_root.1 a
  have t := Cert.Expr.pos Cert.realRoot Reference.at_root.1 b
  change 0 < ((20:ℤ):ℝ)*(-dot n p) + dot (cross pole n) p at m
  change 0 < ((401:ℤ):ℝ)*(-dot n p) + ((40:ℤ):ℝ)*dot (cross pole n) p -
    ((2:ℤ):ℝ)*dot (cross pole (cross pole n)) p at t
  simp only [Int.cast_ofNat] at m t
  exact ⟨m,t⟩

theorem safe {a b d t : ℝ} (v : chords a b d) (p : a < 0)
    (l : 0 ≤ t) (r : t ≤ 1/20) : delta (-t) b d + a < 0 := by
  have e : 0 ≤ 1-20*t := by linarith
  have q := mul_nonneg (mul_nonneg l e) v.1.le
  have z : 0 < -(1-20*t)^2*a + t^2*(401*(-a)+40*b-2*d) := by
    rcases l.eq_or_lt with h|h
    · subst t; simpa using p
    exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) p.le)
      (mul_pos (sq_pos_of_pos h) v.2)
  rw [delta,←lt_sub_iff_add_lt,zero_sub,div_lt_iff₀ (by positivity)]
  linarith only [q,z]

end Motion
end
end Bloom.Plan.MeshCert.Accuracy
