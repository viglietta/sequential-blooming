import Blooming.CornerLegacyFixed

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

def points (X : α → Sample) (k : Fin 30) (i : α) := (X i).ptAt k.val

def Uses (k : Fin 30) (j : Option Flag) := ∀ n, nodeFace j n ∈ corners (core n k)

theorem Uses.eq {j : Option Flag} (m : Uses k j) (x : Sample) :
    dot (real (x.seed.half (nodeFace j _)).1) (x.ptAt k.val) =
      ((x.seed.half (nodeFace j _)).2:ℝ) := x.incident k (m _)

def Carries (ℱ : Filter α) (X : α → Sample) (v : PhysicalTest.Point) (k : Fin 30)
    (f : Plane) := ByPlane ℱ (points X k) v f

theorem carriesH (m : Uses k none) : Carries ℱ X v k (plane .H) := by
  apply mapH
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,EmitPlane.Support.base,real,points] using m.eq (X i)

theorem carriesA (m : Uses k (some .A)) : Carries ℱ X v k (plane .A) := by
  apply mapA
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,EmitPlane.Support.capSeat,
    EmitPlane.Support.fixedC,real,points,neg_div] using m.eq (X i)

theorem carriesa (m : Uses k (some .a)) : Carries ℱ X v k (plane .a) := by
  apply mapa
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,EmitPlane.Support.capSeat,
    EmitPlane.Support.fixedC,real,points,neg_div] using m.eq (X i)

theorem carriesB (m : Uses k (some .B)) : Carries ℱ X v k (plane .B) := by
  apply mapB
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,EmitPlane.Support.capSeat,
    EmitPlane.Support.fixedC,real,points,neg_div] using m.eq (X i)

theorem carriesb (m : Uses k (some .b)) : Carries ℱ X v k (plane .b) := by
  apply mapb
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,EmitPlane.Support.capSeat,
    EmitPlane.Support.fixedC,real,points,neg_div] using m.eq (X i)

theorem carriesC (m : Uses k (some .C)) : Carries ℱ X v k (plane .C) := by
  apply mapC
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,EmitPlane.Support.capSeat,
    EmitPlane.Support.fixedC,real,points,neg_div] using m.eq (X i)

theorem carriesD (m : Uses k (some .D)) : Carries ℱ X v k (plane .D) := by
  apply mapD
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,EmitPlane.Support.capSeat,
    EmitPlane.Support.fixedC,real,points,neg_div] using m.eq (X i)

theorem carriesd (m : Uses k (some .d)) : Carries ℱ X v k (plane .d) := by
  apply mapd
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,EmitPlane.Support.capSeat,
    EmitPlane.Support.fixedC,real,points,neg_div] using m.eq (X i)

theorem carriesZ (m : Uses k (some .Z)) : Carries ℱ X v k (plane .Z) := by
  apply mapZ
  apply Law.ofEq
  intro i
  simpa [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,EmitPlane.Support.capSeat,
    EmitPlane.Support.fixedC,real,points,neg_div] using m.eq (X i)

def Front (x : Sample) := real (x.seed.cScale • EmitPlane.Support.fixedC.1)
def mix (v : PhysicalTest.Point) (t : ℝ) := t • U v .C + (1-t) • ((0,-1,0):V)

structure Limits (ℱ : Filter α) (X : α → Sample) (v : PhysicalTest.Point) : Prop where
  time : Tendsto (fun i => (X i).t) ℱ (𝓝 0)
  align : Align ℱ (fun i => (X i).axes) v
  front : Tendsto (fun i => Front (X i)) ℱ (𝓝 (U v .C))
  blend : ∃ j z : ℝ, 0 < z ∧ mix v j = z • U v .P ∧
    Tendsto (fun i => ((X i).seed.pMix:ℝ)) ℱ (𝓝 j) ∧
    Tendsto (fun i => ((X i).seed.rMix:ℝ)) ℱ (𝓝 j)
  cot : Tendsto (fun i => ((X i).seed.cot:ℝ)) ℱ (𝓝 (Realize.cotan (Realize.smallTurn v)))
  csc : Tendsto (fun i => ((X i).seed.csc:ℝ)) ℱ (𝓝 (Realize.csc (Realize.smallTurn v)))
  probe : Tendsto (fun i => real ((X i).seed.probe)) ℱ (𝓝 (pt v Cert.Ref.Tangent.normal))
  lower : Tendsto (fun i => ((X i).seed.lower:ℝ)) ℱ (𝓝 0)
  upper : Tendsto (fun i => ((X i).seed.upper:ℝ)) ℱ (𝓝 0)
  axial : Tendsto (fun i => ((X i).seed.axial:ℝ)) ℱ (𝓝 (dot (arm v) (relative v 6)))

theorem Limits.eta (s : Limits ℱ X v) :
    Tendsto (fun i => ((X i).seed.η:ℝ)) ℱ (𝓝 0) := by
  have h := s.time.pow 6
  rw [zero_pow (by decide : 6 ≠ 0)] at h
  apply h.congr'
  exact Eventually.of_forall fun i => by simp [Seed.η,Seed.κ,Sample.t];ring

theorem Limits.taper (s : Limits ℱ X v) :
    Tendsto (fun i => ((X i).seed.taper:ℝ)) ℱ (𝓝 0) := by
  have h := s.eta.mul s.csc
  rw [zero_mul] at h
  exact h.congr' (Eventually.of_forall fun i => by simp [Seed.taper])

theorem toUnit {f : Cert.Ref.Face} (h : Law ℱ Y (U v f) 0)
    (z : eval v (plane f).B = dot (pt v (plane f).N) (pt v O)) :
    ByPlane ℱ Y v (plane f) := by
  apply ByPlane.scaled h (mag (pt v (plane f).N))
  · rw [U,Cert.Ref.Panel.unit_pt]
    by_cases e : pt v (plane f).N = 0
    · rw [e,dir,smul_zero,smul_zero]
    exact (reconstruct (Realize.sq_pos e)).symm
  rw [z,sub_self,mul_zero]

end Past
end
end Bloom.Plan.MeshCert
