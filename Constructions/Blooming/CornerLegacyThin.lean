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

def A₀ : V := (-(1/2),1,0)
def C₀ : V := (1/4230:ℝ) • ((-1215,4230,-162):V)
def r₀ : V := (15,0,-1)
def s₀ : V := C₀ + (1/10000:ℝ) • ((1,0,0):V) - A₀
def t₀ : V := s₀ - (1/10000000:ℝ) • r₀

theorem mapA₀ (q : Law ℱ Y A₀ 2) : ByPlane ℱ Y v (plane .A) := by
  apply ByPlane.scaled q 1
  · rw [one_smul];exact (mapped v).1
  change eval v Cert.Ref.A.B - dot (pt v Cert.Ref.A.N) (pt v O) = _
  rw [(mapped v).2.2.1,(mapped v).1]
  norm_num [dot,pt,vec,Cert.Expr.point,Cert.Expr.eval,O,Cert.Ref.old]

theorem mapr₀ (q : Law ℱ Y r₀ 710) : ByPlane ℱ Y v Cert.Ref.r := by
  have r : pt v Cert.Ref.r.N = r₀ := by
    norm_num [r₀,pt,vec,Cert.Expr.point,Cert.Expr.eval,Cert.Ref.r]
  unfold ByPlane
  rw [r]
  change Law ℱ Y r₀ (((0:Int):ℝ)-dot r₀ (pt v O))
  norm_num [r₀,pt,vec,Cert.Expr.point,Cert.Expr.eval,O,Cert.Ref.old,dot]
  exact q

theorem maps₀ : pt v Cert.Ref.s.N = s₀ ∧
    eval v Cert.Ref.s.B - dot (pt v Cert.Ref.s.N) (pt v O) = -2+26/10000 := by
  have q : pt v Cert.Ref.s.N = s₀ := by
    change pt v Cert.Ref.C.N +
      (((1:Int):ℝ)/((10000:Int):ℝ),((0:Int):ℝ),((0:Int):ℝ)) - pt v Cert.Ref.A.N = _
    rw [(mapped v).2.1,(mapped v).1]
    norm_num [s₀,C₀,A₀,Prod.ext_iff]
  refine ⟨q,?_⟩
  rw [q]
  change eval v Cert.Ref.C.B - eval v Cert.Ref.A.B - ((17:Int):ℝ)/((1000:Int):ℝ) - _ = _
  rw [(mapped v).2.2.2,(mapped v).2.2.1,(mapped v).2.1]
  norm_num [s₀,C₀,A₀,dot,pt,vec,Cert.Expr.point,Cert.Expr.eval,O,Cert.Ref.old]

theorem mapt₀ : pt v Cert.Ref.t.N = t₀ ∧
    eval v Cert.Ref.t.B - dot (pt v Cert.Ref.t.N) (pt v O) =
      -2+26/10000-710/10000000 := by
  have q : pt v Cert.Ref.t.N = t₀ := by
    change pt v Cert.Ref.s.N - (((1:Int):ℝ)/((10000000:Int):ℝ)) • pt v Cert.Ref.r.N = _
    rw [maps₀.1]
    norm_num [t₀,r₀,pt,vec,Cert.Expr.point,Cert.Expr.eval,Cert.Ref.r]
  refine ⟨q,?_⟩
  rw [q]
  have x := (maps₀ (v:=v)).2
  rw [maps₀.1] at x
  change eval v Cert.Ref.s.B - dot t₀ (pt v O) = _
  unfold t₀
  rw [dot_swap,dot_minus,dot_right,dot_swap _ s₀]
  have e : dot (pt v O) r₀ = -710 := by
    norm_num [r₀,dot,pt,vec,Cert.Expr.point,Cert.Expr.eval,O,Cert.Ref.old]
  rw [e]
  linarith only [x]

theorem atA (m : Uses k (some .A)) (x : Sample) : dot A₀ (x.ptAt k.val) = 2 := by
  have z := m.eq x
  norm_num [nodeFace,Seed.half,Seed.row,EmitPlane.Support.roof,real,dot] at z
  norm_num [A₀,dot];linarith only [z]

theorem atE (m : Uses k (some .E)) (x : Sample) :
    dot (A₀ + (x.seed.η:ℝ) • ((1/10000000:ℝ) • r₀)) (x.ptAt k.val) =
      2 + (x.seed.η:ℝ) * (710/10000000) := by
  have z := m.eq x
  norm_num [nodeFace,Seed.half,Seed.row,EmitPlane.Support.thinE,EmitPlane.Support.roof,real,dot] at z
  norm_num [A₀,r₀,dot];linarith only [z]

theorem atG (m : Uses k (some .G)) (x : Sample) :
    dot (A₀ + (x.seed.η:ℝ) • s₀) (x.ptAt k.val) =
      2 + (x.seed.η:ℝ) * (-2+26/10000) := by
  have z := m.eq x
  norm_num [nodeFace,Seed.half,Seed.row,EmitPlane.Support.thinG,EmitPlane.Support.roof,
    EmitPlane.Support.fixedC,real,dot] at z
  norm_num [s₀,C₀,A₀,dot];linarith only [z]

end Past
end
end Bloom.Plan.MeshCert
