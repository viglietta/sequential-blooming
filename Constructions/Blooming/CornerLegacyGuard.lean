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

open Angular.Fan (normal constant affine departure)

theorem liftQ (h : Law ℱ Y (U v .c) 0) : ByPlane ℱ Y v (plane .c) := by
  apply toUnit h
  change dot (pt v Cert.Ref.c.N) (pt v (Cert.Ref.old 6)) = _
  change _ = dot (pt v Cert.Ref.c.N) (pt v O)
  rw [←sub_eq_zero,←dot_minus,Cert.Ref.Panel.oldE,Cert.Ref.Panel.rawc,dot_swap,dot_perp]

theorem Limits.Q (s : Limits ℱ X v) (m : Uses k (some .Q)) :
    Carries ℱ X v k (plane .c) := by
  apply liftQ
  refine ⟨_,s.align.height,tendsto_const_nhds.congr' ?_⟩
  refine Eventually.of_forall fun i => ?_
  rw [←Rat.cast_zero]
  exact (m.eq (X i)).symm

theorem Limits.kappa (s : Limits ℱ X v) :
    Tendsto (fun i => Scale.kappa (X i).t) ℱ (𝓝 0) := by
  have h := s.time.pow 3
  rw [zero_pow (by decide : 3 ≠ 0)] at h
  exact h

theorem Limits.mass (s : Limits ℱ X v) :
    Tendsto (fun i => (X i).fan.mass) ℱ (𝓝 0) := by
  have u := s.kappa.div_const 4096
  rw [zero_div] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun i => (X i).fan.mass_nonneg) (fun i => (X i).profile.small.budget)

def nn (x : Sample) := normal x.axes x.fan (Logic.N (register x.input))
def cc (x : Sample) := constant x.fan (Logic.N (register x.input))

theorem guard_eq (x : Sample) :
    real x.seed.guard.1 = nn x + Scale.kappa x.t • x.axes.R ∧
    (x.seed.guard.2:ℝ) = cc x + Scale.kappa x.t*830 := by
  have r := (x.profile.window.fit x.profile.ordered).normal _ le_rfl
  simp only [Seed.guard,Prod.fst_add,Prod.snd_add,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,
    transport_add,transport_smul,Angular.Fan.transport_k,r.1,r.2]
  exact ⟨rfl,rfl⟩

theorem Limits.guardN (s : Limits ℱ X v) :
    Tendsto (fun i => real (X i).seed.guard.1) ℱ (𝓝 (U v .c)) := by
  have t := s.mass.const_mul 3
  rw [mul_zero] at t
  have z : Tendsto (fun i => nn (X i) - (X i).axes.S) ℱ (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => dist_nonneg) ?_
    intro i
    apply (Realize.dist_le_mag ..).trans
    rw [sub_zero]
    exact departure (X i).axes (X i).fan _
  have h := (z.add s.align.height).add (s.kappa.smul s.align.radial)
  rw [zero_add,zero_smul,add_zero] at h
  exact h.congr' (Eventually.of_forall fun i => by rw [sub_add_cancel];exact (guard_eq (X i)).1.symm)

theorem Limits.guardD (s : Limits ℱ X v) :
    Tendsto (fun i => ((X i).seed.guard.2:ℝ)) ℱ (𝓝 0) := by
  have t := s.mass.const_mul 40000
  rw [mul_zero] at t
  have r : Tendsto (fun i => cc (X i)) ℱ (𝓝 0) := by
    apply squeeze t
    refine Eventually.of_forall fun i => ?_
    let x := X i
    have z := height_bound (A:=x.axes) x.fan (y:=0) (by rw [Realize.mag_zero];norm_num)
    have h := affine x.axes x.fan _ le_rfl 0
    have q (a : V) : dot 0 a = 0 := by simp [dot]
    rw [dot_swap x.axes.R,dot_swap x.axes.D,q,q] at z
    simp only [q,zero_sub,neg_inj] at h
    rw [←h] at z
    rw [sub_zero]
    exact z
  have h := r.add (s.kappa.mul_const 830)
  rw [zero_mul,add_zero] at h
  exact h.congr' (Eventually.of_forall fun i => (guard_eq (X i)).2.symm)

theorem Limits.W (s : Limits ℱ X v) (m : Uses k (some .guard)) :
    Carries ℱ X v k (plane .c) := by
  apply liftQ
  exact ⟨_,s.guardN,s.guardD.congr' (Eventually.of_forall fun i => (m.eq (X i)).symm)⟩

end Past
end
end Bloom.Plan.MeshCert
