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

set_option maxHeartbeats 800000

private theorem quot (a b : Cert.Ref.X) : eval v (a/b) = eval v a/eval v b := rfl

local macro "known_rows" : tactic => `(tactic|
  (norm_num [Rows,quot,eval,pt,vec,Cert.Expr.point,Cert.Expr.eval,Cert.Ref.old,
    Cert.Ref.u,O,cross,dot] <;> ring))

theorem mapH (q : Law ℱ Y (0,-1,0) 0) : ByPlane ℱ Y v (plane .H) := by
  apply fixed q (90072/5)
  · ext <;> known_rows
  · known_rows

theorem mapA (q : Law ℱ Y (-1,2,0) 4) : ByPlane ℱ Y v (plane .A) := by
  apply ByPlane.normalized
  apply fixed q (200000)
  · ext <;> known_rows
  · known_rows

theorem mapC (q : Law ℱ Y (-1215,4230,-162) 0) : ByPlane ℱ Y v (plane .C) := by
  apply ByPlane.normalized
  apply fixed q (2)
  · ext <;> known_rows
  · known_rows

theorem mapa (q : Law ℱ Y (25,-10,-2) 1440) : ByPlane ℱ Y v (plane .a) := by
  apply fixed q (18000-18000*v .u)
  · ext <;> known_rows
  · known_rows

theorem mapB (q : Law ℱ Y (1,2,0) 396) : ByPlane ℱ Y v (plane .B) := by
  apply fixed q (200000)
  · ext <;> known_rows
  · known_rows

theorem mapb (q : Law ℱ Y (-25,-10,2) 560) : ByPlane ℱ Y v (plane .b) := by
  apply fixed q (6741)
  · ext <;> known_rows
  · known_rows

theorem mapD (q : Law ℱ Y (135,470,18) 133200) : ByPlane ℱ Y v (plane .D) := by
  apply fixed q (18)
  · ext <;> known_rows
  · known_rows

theorem mapd (q : Law ℱ Y (-254475,-218750,26118) 16732080) : ByPlane ℱ Y v (plane .d) := by
  apply fixed q (81/100)
  · ext <;> known_rows
  · known_rows

theorem mapZ (q : Law ℱ Y (2,0,-15) (-(1/1000))) : ByPlane ℱ Y v (plane .Z) := by
  have h : pt v Cert.Ref.Z.N = (2,0,-15) := by
    change ((-(1:Int)):ℝ) • pt v Cert.Ref.d0 = _
    norm_num [Cert.Ref.d0,pt,vec,Cert.Expr.point,Cert.Expr.eval]
  change ByPlane ℱ Y v Cert.Ref.Z
  unfold ByPlane
  rw [h]
  change Law ℱ Y _ (-(dot (pt v Cert.Ref.d0) (pt v O)) -
    ((1:Int):ℝ)/((1000:Int):ℝ) - dot (2,0,-15) (pt v O))
  have z : pt v Cert.Ref.d0 = (-2,0,15) := by
    norm_num [pt,vec,Cert.Ref.d0,Cert.Expr.point,Cert.Expr.eval]
  rw [z,Int.cast_one,Int.cast_ofNat]
  convert q using 1
  simp [dot];ring

theorem mapped (v : PhysicalTest.Point) :
    pt v Cert.Ref.A.N = (-(1/2),1,0) ∧
    pt v Cert.Ref.C.N = ((1/4230):ℝ) • ((-1215,4230,-162):V) ∧
    eval v Cert.Ref.A.B = 100 ∧ eval v Cert.Ref.C.B = dot (pt v Cert.Ref.C.N) (pt v O) := by
  have a : Rows v 7 8 1 = ((-200000,400000,0):V) := by ext <;> known_rows
  have c : Rows v 3 6 5 = ((-2430,8460,-324):V) := by ext <;> known_rows
  change (((1:Int):ℝ) / (Rows v 7 8 1).2.1) • Rows v 7 8 1 = _ ∧
    (((1:Int):ℝ) / (Rows v 3 6 5).2.1) • Rows v 3 6 5 = _ ∧
    dot (Rows v 7 8 1) (pt v (Cert.Ref.old 7)) / (Rows v 7 8 1).2.1 = _ ∧
    dot (Rows v 3 6 5) (pt v (Cert.Ref.old 3)) / (Rows v 3 6 5).2.1 =
    dot ((((1:Int):ℝ) / (Rows v 3 6 5).2.1) • Rows v 3 6 5) (pt v O)
  rw [a,c]
  norm_num [dot,pt,vec,Cert.Expr.point,Cert.Expr.eval,O,Cert.Ref.old,Prod.ext_iff]

end Past
end
end Bloom.Plan.MeshCert
