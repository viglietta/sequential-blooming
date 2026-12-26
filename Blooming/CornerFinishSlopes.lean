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

def mix (x : Sample) (t : ℝ) := t • Front x + (1-t) • Start.H
def Row (x : Sample) (t : ℝ) (u : V) := ∃ c : ℝ, 0 < c ∧ u = c • mix x t
variable {u w : V} {l r : ℝ}

theorem Row.thin (h : Row x r u) : Thin u := by
  obtain ⟨c,_,rfl⟩ := h
  rw [Thin,dot_left,mix,dot_swap,dot_plus,dot_right,dot_right,dot_swap _ (Front x),at_front]
  norm_num [axis,Start.H,EmitPlane.Support.fixedC,real,dot]

theorem Row.aligned (h : Row x r u) (a : Row x l w) (g : l < r)
    (b : 0 < (x.seed.cScale:ℝ)) :
    dot w (edge u) < 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := a
  rw [dot_left,edge,left_scale,dot_right]
  refine mul_neg_of_pos_of_neg hq (mul_neg_of_pos_of_neg hp ?_)
  have e : dot (mix x l) (cross (mix x r) axis) =
      (r-l)*((x.seed.cScale:ℝ)*(-18549)) := by
    simp only [mix,Front,Angular.Fan.transport_smul]
    norm_num [axis,Start.H,EmitPlane.Support.fixedC,real,dot,cross]
    ring
  rw [e]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr g) (mul_neg_of_pos_of_neg b (by norm_num))

theorem row (x : Sample) {j : Flag} (e : j = .P ∨ j = .R) :
    Row x (blendAt j x) (unitF x j) := by
  refine ⟨_,x.valid.signs.factor_pos (Pattern.label j),?_⟩
  change (body x).plane (number (Pattern.label j)) = _
  rw [x.valid.signs.plane_eq,Raw.plane,dir]
  change (_:ℝ) • real (x.seed.row j).1 = _
  rw [(Past.atMix e x).1]
  rfl

theorem rowC (o : Order x) : Row x 1 (unitF x .C) := by
  let a := (x.seed.cScale:ℝ)
  let q := x.seed.planes.raw.factor (Pattern.label .C)
  have b : 0 < q := x.valid.signs.factor_pos _
  refine ⟨q/a,div_pos b o.scale,?_⟩
  change (body x).plane (number (Pattern.label .C)) = _
  rw [x.valid.signs.plane_eq,mix,sub_self,one_smul,zero_smul,add_zero,
    Front,Angular.Fan.transport_smul,smul_smul,div_mul_cancel₀ _ o.scale.ne']
  rfl

theorem rowP (x : Sample) : Row x (P x) (unitF x .P) := row x (.inl rfl)
theorem rowR (x : Sample) : Row x (R x) (unitF x .R) := row x (.inr rfl)
theorem rowH (x : Sample) : Row x 0 Start.H := ⟨1,one_pos,by simp [mix]⟩

end Chain
end Finish
end
end Bloom.Plan.MeshCert
