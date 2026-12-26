import Blooming.CornerLegacyLaw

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

open Cert.Ref (A B C a r s t On solved regular)
open Cert.Ref.Tangent (normal edge)

def endPlane : Plane := ⟨edge, Cert.V.dot edge (node 6)⟩
def probePlane : Plane := ⟨normal, Cert.V.dot normal O⟩

def selected : Nat → Plane × Plane × Plane
  | 6 => (C,plane .c,endPlane)
  | 18 => (A,r,B)
  | 19 => (A,s,r)
  | 20 => (A,s,C)
  | 21 => (A,t,a)
  | 22 => (plane .c,a,probePlane)
  | 23 => (C,a,probePlane)
  | i => (plane (Cert.Ref.triple i).1,plane (Cert.Ref.triple i).2.1,plane (Cert.Ref.triple i).2.2)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem good : ∀ i : Fin 24,
    regular (selected i).1 (selected i).2.1 (selected i).2.2 = true := by decide +kernel

def Lies (v : PhysicalTest.Point) (j : Nat) :=
  On realRoot v (selected j).1 (node j) ∧ On realRoot v (selected j).2.1 (node j) ∧
    On realRoot v (selected j).2.2 (node j)

def Generated (ℱ : Filter α) (X : α → Sample) (v : PhysicalTest.Point) (k : Fin 30) (j : Nat) :=
  ByPlane ℱ (fun i => (X i).ptAt k.val) v (selected j).1 ∧
  ByPlane ℱ (fun i => (X i).ptAt k.val) v (selected j).2.1 ∧
  ByPlane ℱ (fun i => (X i).ptAt k.val) v (selected j).2.2

theorem Generated.result (box : Cert.Brackets bounds v) {j : Nat} (hj : j < 24)
    (l : Lies v j) (g : Generated ℱ X v k j) :
    Tendsto (fun i => (X i).ptAt k.val) ℱ (𝓝 (relative v j)) := by
  have nz : dot (pt v (selected j).1.N)
      (cross (pt v (selected j).2.1.N) (pt v (selected j).2.2.N)) ≠ 0 := by
    rcases (Bool.or_eq_true _ _).mp (good ⟨j,hj⟩) with q|q
    · exact (Cert.Expr.pos realRoot box q).ne'
    · exact (neg_pos.mp (Cert.Expr.pos realRoot box q)).ne
  exact Law.solve nz (g.1.toPt l.1) (g.2.1.toPt l.2.1) (g.2.2.toPt l.2.2)

end Past
end
end Bloom.Plan.MeshCert
