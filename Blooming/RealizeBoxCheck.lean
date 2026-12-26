import Blooming.RealizeBox

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

namespace Box
def check (u : Pt) (i j k : Face) : Bool :=
  let a := unit (plane i).N
  let b := unit (plane j).N
  let c := unit (plane k).N
  let x := node (i₀ i)-O
  let y := node (i₀ j)-O
  let z := node (i₀ k)-O
  let D := Cert.V.dot a (Cert.V.cross b c)
  let X := Cert.V.dot u (Cert.V.cross b c)
  let Y := Cert.V.dot u (Cert.V.cross c a)
  let Z := Cert.V.dot u (Cert.V.cross a b)
  let E := (5000:Cert.Ref.X) * D - (X * Cert.V.dot a x + Y * Cert.V.dot b y + Z * Cert.V.dot c z)
  let pos := Cert.Expr.positive bounds
  pos D && pos X && pos Y && pos Z && pos E

set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

theorem verified :
    check ⟨1,0,1⟩ .D .d .H = true ∧
    check ⟨-1,0,1⟩ .D .d .H = true ∧
    check ⟨0,1,1⟩ .D .d .H = true ∧
    check ⟨0,-1,1⟩ .D .d .H = true ∧
    check ⟨0,0,-1⟩ .H .C .B = true := by decide +kernel

theorem sound (box : Cert.Brackets bounds v) {u : Pt} {fa fb fc : Face}
    (q : check u fa fb fc = true) : limiting v (pt v u) fa fb fc := by
  simp only [check,Bool.and_eq_true] at q
  obtain ⟨⟨⟨⟨d,x⟩,y⟩,z⟩,p⟩ := q
  refine ⟨Cert.Expr.pos Cert.realRoot box d,Cert.Expr.pos Cert.realRoot box x,
    Cert.Expr.pos Cert.realRoot box y,Cert.Expr.pos Cert.realRoot box z,?_⟩
  have e := Cert.Expr.pos Cert.realRoot box p
  have n : ((5000:Int):ℝ) = 5000 := by norm_num
  rw [← n]
  exact e

end Box
end
end Bloom.Realize
