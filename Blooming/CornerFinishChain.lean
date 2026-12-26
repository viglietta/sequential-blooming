import Blooming.CornerFinishRest
import Blooming.CornerStartSeparate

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

def P (x : Sample) := (x.seed.pMix:ℝ)
def R (x : Sample) := (x.seed.rMix:ℝ)
def E (x : Sample) := (x.seed.η:ℝ)
def form (x : Sample) (m : ℝ) (q : V) :=
  m * dot (Front x) q + (1-m) * dot Start.H q + E x*m*(1-m)

structure Order (x : Sample) : Prop where
  small : 0 < P x
  next : P x < R x
  large : R x < 1
  scale : 0 < (x.seed.cScale:ℝ)
  points : dot (sumAt x .P) Start.H < 0

theorem positive (x : Sample) : 0 < E x := by
  have q : 0 < (x.seed.t:ℝ) := x.profile.scale.pos
  unfold E EmitPlane.Seed.η EmitPlane.Seed.κ
  push_cast
  positivity

theorem after_C (o : Order x) {q : V} (u : 0 ≤ dot (Front x) q)
    (eq : form x (R x) q = 0) :
    dot Start.H q ≤ -E x * R x ∧ form x (P x) q ≤ 0 := by
  have r := o.small.trans o.next
  have b : dot Start.H q ≤ -E x * R x := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr o.large)
    unfold form at eq
    linarith only [eq,mul_nonneg r.le u]
  refine ⟨b,?_⟩
  unfold form at eq ⊢
  apply le_of_mul_le_mul_left _ r
  have cm := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr o.next.le)
  have gap := mul_nonneg (mul_nonneg (mul_nonneg (positive x).le r.le)
    (sub_nonneg.mpr (o.next.trans o.large).le)) (sub_nonneg.mpr o.next.le)
  linarith only [congrArg (fun y : ℝ => P x*y) eq,cm,gap]

theorem after_R (o : Order x) {q : V} (u : 0 ≤ form x (R x) q)
    (eq : form x (P x) q = 0) :
    dot Start.H q ≤ -E x * P x * R x := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr o.next)
  unfold form at eq u
  linarith only [congrArg (fun y : ℝ => R x*y) eq,mul_nonneg o.small.le u]

theorem forms (x : Sample) (q : V) {j : Flag} (e : j = .P ∨ j = .R) :
    dot (sumAt x j) q - ((x.seed.row j).2:ℝ) = form x (blendAt j x) q := by
  rw [(Past.atMix e x).2,sumAt,dot_swap,dot_plus,dot_right,dot_right,dot_swap _ (Front x)]
  rw [dot_swap q ((0,-1,0):V)]
  unfold form E Start.H
  ring

theorem based (x : Sample) (q : V) {j : Flag} (e : j = .P ∨ j = .R) :
    dot ((body x).plane (x.specimen.index j).succ) q - (body x).offset (x.specimen.index j).succ =
      x.seed.planes.raw.factor (Pattern.label j) * form x (blendAt j x) q := by
  change dot ((body x).plane (number (Pattern.label j))) _ -
    (body x).offset (number (Pattern.label j)) = _
  rw [x.valid.signs.plane_eq,x.valid.signs.offset_eq,Raw.plane_dot,Raw.level,
    ← mul_sub,← forms _ _ e,←(Past.atMix e x).1]
  rfl

theorem root (x : Sample) (q : V) :
    dot ((body x).plane (x.specimen.index .C).succ) q - (body x).offset (x.specimen.index .C).succ =
      x.seed.planes.raw.factor (Pattern.label .C) * dot (real EmitPlane.Support.fixedC.1) q := by
  change dot ((body x).plane (number (Pattern.label .C))) _ -
    (body x).offset (number (Pattern.label .C)) = _
  rw [x.valid.signs.plane_eq,x.valid.signs.offset_eq,Raw.plane_dot,Raw.level]
  change _ - _ * ((0:ℚ):ℝ) = _
  rw [Rat.cast_zero,mul_zero,sub_zero]
  rfl

theorem at_front (x : Sample) (q : V) :
    dot (Front x) q = (x.seed.cScale:ℝ) * dot (real EmitPlane.Support.fixedC.1) q := by
  rw [Front,Angular.Fan.transport_smul,dot_left]

end Chain
end Finish
end
end Bloom.Plan.MeshCert
