import Blooming.CornerBoxSeedSlab

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane
open Angular.Fan (Window Profile)
open Mesh.Frame (Point)
variable {n : Nat} {b : Seed n}

namespace Probe

def distance (q : EmitPlane.Support) (p : V) := (q.2 : ℝ) - dot (real q.1) p

structure Split (b : Seed n) : Prop where
  norm : 0 ≤ (b.cScale:ℝ) ∧ (b.cScale:ℝ) ≤ 1/1000
  left : 0 ≤ (b.pMix:ℝ) ∧ (b.pMix:ℝ) ≤ 999/1000
  right : 0 ≤ (b.rMix:ℝ) ∧ (b.rMix:ℝ) ≤ 999/1000

variable {p : V}

theorem Slab.bounds (l : Slab p) :
    129 ≤ p.1 ∧ p.1 ≤ 150 ∧ 60 ≤ p.2.1 ∧ p.2.1 ≤ 76 ∧
    756 ≤ p.2.2 ∧ p.2.2 ≤ 831 := by
  obtain ⟨x,a,c,d,e,f,g,h,i⟩ := l.radial
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem Slab.mix (l : Slab p) (j : ℚ) (h : 0 ≤ (j:ℝ) ∧ (j:ℝ) ≤ 999/1000)
    (z : 0 ≤ (b.η:ℝ) ∧ (b.η:ℝ) ≤ 1/2) (m : Split b) :
    0 < distance (b.mixer j) p := by
  have k : 1/1000 ≤ 1-(j:ℝ) := by linarith only [h]
  have y : (1/1000)*60 ≤ (1-(j:ℝ)) * p.2.1 :=
    mul_le_mul k l.bounds.2.2.1 (by norm_num) (by linarith only [k])
  have jc := Angular.Fan.between le_rfl le_rfl h m.norm
  have q := mul_le_mul_of_nonneg_left l.wall (show 0 ≤ (j:ℝ)*b.cScale by linarith only [jc])
  have k' := mul_le_mul_of_nonneg_right jc.2 (by norm_num : (0:ℝ) ≤ 11)
  have small := Angular.Fan.between le_rfl le_rfl z h
  have t := mul_le_mul_of_nonneg_right small.2 (show 0 ≤ 1-(j:ℝ) by linarith only [k])
  have i : 0 ≤ ((1-(j:ℝ))*p.2.1)/2 - (b.η:ℝ)*j*(1-j) := by
    have r := mul_le_mul_of_nonneg_right (show 1 ≤ p.2.1 by linarith only [l.bounds])
      (show 0 ≤ 1-(j:ℝ) by linarith only [k])
    linarith only [r,t,h]
  norm_num [distance,Seed.mixer,real,EmitPlane.Support.fixedC,EmitPlane.Support.base,dot]
  linarith only [i,q,k',y]

theorem Slab.thinE (l : Slab p) {η : ℚ} (z : 0 ≤ (η:ℝ) ∧ (η:ℝ) ≤ 1/2) :
    0 < distance (EmitPlane.Support.thinE η) p := by
  have g : 15*p.1-p.2.2 ≤ 2500 := by linarith only [l.bounds]
  have h := mul_le_mul_of_nonneg_left g z.1
  norm_num [distance,EmitPlane.Support.thinE,EmitPlane.Support.roof,real,dot]
  linarith only [l.thin,h,z]

theorem Slab.thinG (l : Slab p) {η : ℚ} (z : 0 ≤ (η:ℝ) ∧ (η:ℝ) ≤ 1/2) :
    0 < distance (EmitPlane.Support.thinG η) p := by
  have g := mul_le_mul_of_nonneg_left l.wall z.1
  have h := mul_le_mul_of_nonneg_left l.bounds.2.1 z.1
  have d := mul_le_mul_of_nonneg_left l.thin (show 0 ≤ 1-(η:ℝ) by linarith only [z])
  norm_num [distance,EmitPlane.Support.thinG,EmitPlane.Support.roof,
    EmitPlane.Support.fixedC,real,dot]
  linarith only [g,h,d,z]

end Probe
end
end Bloom.Plan.MeshCert
