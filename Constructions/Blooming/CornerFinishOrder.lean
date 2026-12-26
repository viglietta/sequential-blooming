import Blooming.CornerFinishChain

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

theorem Cstrict (scale : 0 < (x.seed.cScale:ℝ)) (k : Fin 30)
    (u : Pattern.label .C ∉ corners (core (N x) k)) :
    dot (Front x) (x.ptAt k.val) < 0 := by
  have h : dot (real EmitPlane.Support.fixedC.1) (x.ptAt k.val) < ((0:ℚ):ℝ) := by
    have h := x.valid.signs.strict_raw (core_mem (N x) k) u
    have e : (⟨k.val%30,Nat.mod_lt _ (by decide)⟩ : Fin 30) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    change dot _ (real (x.seed.planes.raw.locate (core (N x)
      ⟨k.val%30,Nat.mod_lt _ (by decide)⟩))) < _
    rw [e]
    exact h
  rw [Rat.cast_zero] at h
  rw [at_front]
  exact mul_neg_of_pos_of_neg scale h

theorem pos_mix {j : Flag} (g : dot (sumAt x j) Start.H < 0)
    (c : 0 < (x.seed.cScale:ℝ)) : 0 < blendAt j x := by
  have a : dot (Front x) Start.H < 0 := by
    rw [at_front]
    apply mul_neg_of_pos_of_neg c
    norm_num [Start.H,dot,EmitPlane.Support.fixedC,real]
  rw [sumAt,dot_swap,dot_plus,dot_right,dot_right,dot_swap _ (Front x)] at g
  have t : dot Start.H Start.H = 1 := by norm_num [Start.H,dot]
  change blendAt j x * dot (Front x) Start.H + (1-blendAt j x)*dot Start.H Start.H < 0 at g
  rw [t] at g
  by_contra! e
  linarith only [g,e,mul_nonneg_of_nonpos_of_nonpos e a.le]

theorem recover (scale : 0 < (x.seed.cScale:ℝ))
    (p : dot (sumAt x .P) Start.H < 0) (r : dot (sumAt x .R) Start.H < 0) : Order x := by
  have t : 0 < P x := pos_mix p scale
  have s : 0 < R x := pos_mix r scale
  have b : dot Start.H (x.ptAt 2) = 0 := by
    have e : Past.Uses 2 none := by intro; simp [nodeFace,core,Pattern.fixed,corners]
    simpa [Start.H,nodeFace,EmitPlane.Seed.half,EmitPlane.Support.base,real] using e.eq x
  have h : form x (P x) (x.ptAt 2) = 0 := by
    have e : Past.Uses 2 (some .P) := by intro; simp [nodeFace,core,Pattern.fixed,corners]
    have u := Past.hits (j:=.P) (.inl rfl) e x
    change form x (blendAt .P x) (x.ptAt (2:Fin 30).val) = 0
    rw [← forms _ _ (.inl rfl),u,(Past.atMix (.inl rfl) x).2,sub_self]
  have c : dot (Front x) (x.ptAt 2) = -E x*(1-P x) := by
    unfold form at h
    rw [b] at h
    apply mul_left_cancel₀ t.ne'
    linarith only [h]
  have u : P x < 1 := by
    have v : dot (Front x) (x.ptAt 2) < 0 :=
      Cstrict scale 2 (by simp [core,Pattern.fixed,corners])
    rw [c,neg_mul] at v
    exact sub_pos.mp (pos_of_mul_pos_right (neg_neg_iff_pos.mp v) (positive x).le)
  have l : P x < R x := by
    have v : form x (R x) (x.ptAt 2) < 0 := by
      have a : dot (real (x.seed.row .R).1) (x.ptAt 2) < ((x.seed.row .R).2:ℝ) :=
        x.valid.signs.strict_raw (core_mem (N x) 2) (f:=Pattern.label .R)
          (by simp [core,Pattern.fixed,corners])
      rw [(Past.atMix (.inr rfl) x).1] at a
      rw [←sub_neg,forms x _ (.inr rfl)] at a
      exact a
    rw [form,b,c] at v
    apply lt_of_mul_lt_mul_left _ (mul_nonneg (positive x).le s.le)
    linarith only [v]
  have m : R x < 1 := by
    have v : dot (Front x) (x.ptAt 24) < 0 :=
      Cstrict scale 24 (by simp [core,Pattern.fixed,corners])
    rw [Past.divided,neg_mul,neg_mul] at v
    have y : 0 < E x * (1-P x) * (1-R x) := neg_neg_iff_pos.mp v
    exact sub_pos.mp (pos_of_mul_pos_right y (mul_nonneg (positive x).le (sub_nonneg.mpr u.le)))
  exact ⟨t,l,m,scale,p⟩

end Chain
end Finish
end
end Bloom.Plan.MeshCert
