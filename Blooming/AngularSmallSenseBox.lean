import Blooming.AngularSmallSenseLower
import Blooming.EmitPlaneLift
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Cert (Expr Brackets realRoot)
open Cert.Ref (bounds plane unit O)
open Cert.Ref.Tangent (edge)
open Cert.Ref.Panel (pt eval U delta dot_eval cross_pt sub_pt)
open Realize (atCorner corner arm)

def dep := Cert.V.cross (unit (plane .c).N) edge
def radial (i : ℕ) := Cert.V.dot edge (corner i-O)
def depth (i : ℕ) := Cert.V.dot dep (corner i-O)

def fits (a b : ℤ) (e : Cert.Ref.X) :=
  Expr.positive bounds (e-Expr.integer a) && Expr.positive bounds (Expr.integer b-e)
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem check :
    fits 900 904 (radial 6) = true ∧ fits (-1) 1 (depth 6) = true ∧
    fits 2587 2593 (radial 4) = true ∧ fits 301 306 (depth 4) = true ∧
    fits 828 832 (radial 28) = true ∧ fits 94 100 (depth 28) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

variable {x : PhysicalTest.Point}

theorem radial_value (j : ℕ) :
    eval x (radial j) = dot (arm x) (atCorner x j) := by
  rw [radial,dot_eval,sub_pt]
  rfl
theorem depth_value (j : ℕ) :
    eval x (depth j) = dot (cross (U x .c) (arm x)) (atCorner x j) := by
  rw [depth,dot_eval,sub_pt,dep,cross_pt]
  rfl

open Filter Topology

theorem eventually {α : Type} {ℱ : Filter α} (box : Brackets bounds x)
    {a b : ℤ} {e : Cert.Ref.X} (h : fits a b e = true) {f : α → ℝ} {t : ℝ}
    (m : eval x e = t) (s : Tendsto f ℱ (𝓝 t)) :
    ∀ᶠ i in ℱ, (a:ℝ) ≤ f i ∧ f i ≤ (b:ℝ) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp h
  have u : 0 < eval x e - (a:ℝ) := Expr.pos realRoot box l
  have v : 0 < (b:ℝ) - eval x e := Expr.pos realRoot box r
  rw [m] at u v
  filter_upwards [s.eventually (Icc_mem_nhds (sub_pos.mp u) (sub_pos.mp v))] with i hi
  exact hi

end Local
end
end Bloom.Angular.Sense
