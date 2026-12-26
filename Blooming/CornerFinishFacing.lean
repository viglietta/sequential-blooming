import Blooming.CornerFinishOrder
import Blooming.CornerStartCheck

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
open Start (H)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem angles (box : Cert.Brackets bounds v) :
    dot (U v .C) Start.H < 0 ∧ dot (U v .P) Start.H < 0 := by
  rw [← Start.hh_eval v]
  have test (b : Cert.Ref.Pt) (p : Cert.Expr.positive bounds
      (-Cert.V.dot b Start.hh) = true) :
      dot (pt v b) (pt v Start.hh) < 0 :=
    neg_pos.mp (Cert.Expr.pos Cert.realRoot box p)
  exact ⟨test (Cert.Ref.unit Cert.Ref.C.N) (by decide +kernel),
    test (Cert.Ref.unit Cert.Ref.P.N) (by decide +kernel)⟩

theorem ordered (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Order (X i) := by
  obtain ⟨a,b⟩ := angles box
  have c : Tendsto (fun _ => Start.H) ℱ (𝓝 Start.H) := tendsto_const_nhds
  have t {j : Flag} (e : j = .P ∨ j = .R) :
      ∀ᶠ i in ℱ, dot (sumAt (X i) j) Start.H < 0 := by
    obtain ⟨k,p,w,_⟩ := h.sum e
    exact (tend_dot w c).eventually (gt_mem_nhds
      (show dot (k • U v .P) Start.H < 0 by rw [dot_left];exact mul_neg_of_pos_of_neg p b))
  filter_upwards [(tend_dot h.front c).eventually (gt_mem_nhds a),
    t (j:=.P) (.inl rfl),t (j:=.R) (.inr rfl)] with i u q z
  apply recover _ q z
  rw [at_front] at u
  norm_num [Start.H,EmitPlane.Support.fixedC,dot,real] at u
  exact_mod_cast u

end Chain
end Finish
end
end Bloom.Plan.MeshCert
