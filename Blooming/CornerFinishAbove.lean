import Blooming.CornerFinishBounds

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
namespace Chain
open Past (Front sumAt blendAt)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem above {u w : V} (good : Good u) (onA : dot roof w = 0)
    (atP : dot u w ≤ 0) (pos : 0 < w.2.1) :
    24/5*w.2.1 < w.2.2 := by
  obtain ⟨a,c⟩ := good
  norm_num [roof,dot] at a c onA atP
  apply lt_of_mul_lt_mul_left _ (neg_pos.mpr c).le
  linarith only [atP,mul_pos a pos,congrArg (fun r : ℝ => r*u.1) onA]

theorem clear_tilt {u w : V} (onA : dot roof w = 0)
    (pos : 0 < w.2.1) (high : 24/5*w.2.1 < w.2.2)
    (eq : Spatial.sq u = Spatial.sq w) (h : u.2.2 = w.2.2) :
    0 < dot tilt u := by
  norm_num [roof,dot] at onA
  have e : w.1 = 2*w.2.1 := by linarith only [onA]
  simp only [Spatial.sq,dot,e,h] at eq
  have k : -(9/4)*w.2.1 ≤ u.1 := by
    by_contra! b
    have p := mul_pos_of_neg_of_neg (sub_neg.mpr b) (show u.1 + -(9/4)*w.2.1 < 0 by linarith)
    nlinarith only [p,eq,sq_nonneg u.2.1,sq_nonneg w.2.1]
  norm_num [tilt,dot,h]
  linarith

end Chain
end Finish
end
end Bloom.Plan.MeshCert
