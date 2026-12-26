import Blooming.CornerLegacyRows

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

def blendAt (j : Flag) (x : Sample) :=
  if j = .P then (x.seed.pMix:ℝ) else (x.seed.rMix:ℝ)

def sumAt (x : Sample) (j : Flag) :=
  blendAt j x • Front x + (1-blendAt j x) • ((0,-1,0):V)

theorem atMix {j : Flag} (q : j = .P ∨ j = .R) (x : Sample) :
    real (x.seed.row j).1 = sumAt x j ∧
    ((x.seed.row j).2:ℝ) = -(x.seed.η:ℝ) * blendAt j x * (1-blendAt j x) := by
  rcases q with rfl|rfl <;>
    simp [Seed.row,Seed.mixer,transport_add,transport_smul,EmitPlane.Support.base,sumAt,
      Front,blendAt] <;> simp [real]

theorem hits {j : Flag} (q : j = .P ∨ j = .R) (m : Uses k (some j)) (x : Sample) :
    dot (sumAt x j) (x.ptAt k.val) =
      -(x.seed.η:ℝ) * blendAt j x * (1-blendAt j x) := by
  rw [←(atMix q x).1,←(atMix q x).2]
  exact m.eq x

theorem Limits.sum {j : Flag} (s : Limits ℱ X v) (q : j = .P ∨ j = .R) :
    ∃ z : ℝ, 0 < z ∧
      Tendsto (fun i => sumAt (X i) j) ℱ (𝓝 (z • U v .P)) ∧
      Tendsto (fun i => (((X i).seed.row j).2:ℝ)) ℱ (𝓝 0) := by
  obtain ⟨u,z,p,e,l,r⟩ := s.blend
  have m : Tendsto (fun i => blendAt j (X i)) ℱ (𝓝 u) := by
    rcases q with rfl|rfl
    · exact l
    · exact r
  have b := m.const_sub 1
  refine ⟨z,p,?_,?_⟩
  · rw [←e]
    exact (m.smul s.front).add (b.smul tendsto_const_nhds)
  have g := (s.eta.neg.mul m).mul b
  rw [neg_zero,zero_mul,zero_mul] at g
  exact g.congr' (Eventually.of_forall fun i => (atMix q (X i)).2.symm)

theorem Limits.P {j : Flag} (s : Limits ℱ X v) (q : j = .P ∨ j = .R)
    (m : Uses k (some j)) : Carries ℱ X v k (plane .P) := by
  obtain ⟨z,p,a,b⟩ := s.sum q
  have t : Law ℱ (points X k) (z • U v .P) 0 := by
    refine ⟨_,a,b.congr' ?_⟩
    exact Eventually.of_forall fun i => ((atMix q (X i)).2.trans (hits q m (X i)).symm)
  have t' := t.scale z⁻¹
  rw [inv_smul_smul₀ p.ne',mul_zero] at t'
  exact toUnit t' rfl

theorem Limits.normal {j : Flag} (s : Limits ℱ X v) (q : j = .P ∨ j = .R) :
    Tendsto (fun i => (X i).specimen.plane (some j)) ℱ (𝓝 (U v .P)) := by
  have h : Spatial.sq (U v .P) = 1 := by
    rw [Cert.Ref.Panel.parentC]
    exact (Spatial.norm (cayley ..)).trans (Cert.Ref.Panel.unitC v)
  have nz : U v .P ≠ 0 := by intro e;simp [e,Spatial.sq,dot] at h
  obtain ⟨z,p,a,_⟩ := s.sum q
  have r := Realize.tend_dir a (smul_ne_zero p.ne' nz)
  rw [dir_scale p,Realize.unit_dir h] at r
  apply r.congr'
  refine Eventually.of_forall fun i => ?_
  let x := X i
  change dir (sumAt x j) = x.valid.signs.body.plane (number (Pattern.label j))
  rw [x.valid.signs.plane_eq,← (atMix q x).1]
  rfl

end Past
end
end Bloom.Plan.MeshCert
