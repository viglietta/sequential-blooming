import Blooming.CornerLegacyMix

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane Filter Topology
open Cert.Ref (bounds plane Plane node O base)
open Cert.Ref.Panel (relative U pt eval)
open Cert (realRoot)
open Realize (arm tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past

open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (transport_add transport_smul transport_sub)
variable {k : Fin 30}

theorem distinct (x : Sample) : (x.seed.pMix:ℝ) ≠ x.seed.rMix := by
  intro hl
  have e : x.seed.pMix = x.seed.rMix := by exact_mod_cast hl
  let n := Logic.N (register x.input)
  have g := x.valid.signs.tight _ (core_mem n 17) (Pattern.label .R)
    (by simp [core,Pattern.fixed,corners])
  have q := x.valid.signs.slack _ (core_mem n 17) (Pattern.label .P)
    (by simp [core,Pattern.fixed,corners,Pattern.label])
  simp only [Planes.raw,Seed.planes,Pattern.label,Seed.half,Seed.row,e] at q g
  exact (ne_of_lt q) g

theorem part {a b u t y : ℝ} (ne : a ≠ b)
    (l : a*u+(1-a)*y = -t*a*(1-a))
    (r : b*u+(1-b)*y = -t*b*(1-b)) :
    u = -t*(1-a)*(1-b) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination (1-b)*l - (1-a)*r

theorem divided (x : Sample) :
    dot (Front x) (x.ptAt 24) =
      -(x.seed.η:ℝ)*(1-(x.seed.pMix:ℝ))*(1-(x.seed.rMix:ℝ)) := by
  have a : Uses 24 (some .P) := by intro; simp [nodeFace,core,Pattern.fixed,corners,Pattern.label]
  have b : Uses 24 (some .R) := by intro; simp [nodeFace,core,Pattern.fixed,corners,Pattern.label]
  have h := hits (.inl rfl) a x
  have t := hits (.inr rfl) b x
  simp only [sumAt,blendAt,ite_true,show (Flag.R = .P) = False by decide,ite_false] at h t
  rw [dot_swap,dot_plus,dot_right,dot_right,dot_swap _ (Front x)] at h t
  exact part (distinct x) h t

theorem Limits.C24 (s : Limits ℱ X v) : Carries ℱ X v 24 (plane .C) := by
  obtain ⟨j,_,_,_,p,r⟩ := s.blend
  have g := (s.eta.neg.mul (p.const_sub 1)).mul (r.const_sub 1)
  rw [neg_zero,zero_mul,zero_mul] at g
  exact toUnit ⟨_,s.front,g.congr' (Eventually.of_forall fun i => (divided (X i)).symm)⟩
    (mapped v).2.2.2

end Past
end
end Bloom.Plan.MeshCert
