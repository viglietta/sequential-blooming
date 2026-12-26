import Blooming.CornerFinishNodes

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

structure Grid where
  r : Bool
  d : Bool
  h : Bool
  deriving DecidableEq, Fintype

def radial (g : Grid) : ℝ := if g.r then 832 else 788
def depth (g : Grid) : ℝ := if g.d then 8 else -8
def height (x : Sample) (g : Grid) : ℝ := if g.h then 0 else -(9*x.fan.mass)
def point (x : Sample) (g : Grid) := lift x.axes ⟨radial g,depth g,height x g⟩
def boxPt (v : PhysicalTest.Point) (g : Grid) := atMark v (radial g) (depth g) 0

theorem grid_limit (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) (g : Grid) :
    Tendsto (fun i => point (X i) g) ℱ (𝓝 (boxPt v g)) := by
  have cost : Tendsto (fun i => (X i).fan.mass) ℱ (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      have a := h.kappa.div_const 4096
      rwa [zero_div] at a)
      (fun i => (X i).fan.mass_nonneg) (fun i => (X i).profile.small.budget)
  refine h.align.limit box tendsto_const_nhds tendsto_const_nhds ?_
  simp only [height]
  split
  · exact tendsto_const_nhds
  have a := (cost.const_mul 9).neg
  rwa [mul_zero,neg_zero] at a

theorem endpoint (a b t c k : ℝ) (lo : a ≤ t) (hi : t ≤ b) :
    ∃ i : Bool, (if i then b else a)*c + k ≤ t*c+k := by
  rcases le_total 0 c with h|h
  · exact ⟨false,add_le_add_left (mul_le_mul_of_nonneg_right lo h) _⟩
  exact ⟨true,add_le_add_left (mul_le_mul_of_nonpos_right hi h) _⟩

theorem below (x : Sample) (u : V) {r d h : ℝ}
    (lr : 788 ≤ r) (ur : r ≤ 832) (ld : -8 ≤ d) (ud : d ≤ 8)
    (lh : -(9*x.fan.mass) ≤ h) (uh : h ≤ 0) :
    ∃ g, dot u (point x g) ≤ dot u (lift x.axes ⟨r,d,h⟩) := by
  let y := (det x.axes)⁻¹ • u
  let a := dot y (cross x.axes.D x.axes.S)
  let b := dot y (cross x.axes.S x.axes.R)
  let c := dot y (cross x.axes.R x.axes.D)
  have form (r d h : ℝ) : dot u (lift x.axes ⟨r,d,h⟩) = r*a + d*b + h*c := by
    simp only [a,b,c,y,lift,dot_right,dot_left,dot_plus]
    ring
  obtain ⟨i,p⟩ := endpoint _ _ _ a 0 lr ur
  obtain ⟨j,q⟩ := endpoint _ _ _ b 0 ld ud
  obtain ⟨k,z⟩ := endpoint _ _ _ c 0 lh uh
  refine ⟨⟨i,j,k⟩,?_⟩
  rw [point,form,form]
  simp only [radial,depth,height]
  linarith only [p,q,z]

theorem grid (x : Sample) (i : Fin (N x)) (s : Bool) (u : V) :
    ∃ g, dot u (point x g) ≤ dot u (x.valid.table.atPoint (New.strip i s).triple) := by
  rw [site x.valid x.profile.small x.profile.window.sound.det x.profile.localCert]
  let r := if s then x.fan.left x.slope i else x.fan.right (Scale.kappa x.t) i
  have l : 788 ≤ r ∧ r ≤ 832 := by
    have b : 788 < x.fan.left x.slope i ∧ x.fan.left x.slope i < 793 ∧
        830 ≤ x.fan.right (Scale.kappa x.t) i ∧ x.fan.right (Scale.kappa x.t) i < 831 :=
      x.profile.small.bounds i
    unfold r
    split <;> constructor <;> linarith only [b]
  obtain ⟨d,e⟩ := x.fan.size l.1 l.2 i
  exact below x u l.1 l.2 ((by norm_num : (-8:ℝ) ≤ -1).trans d.le) e.le (x.fan.ridge_bound l.1 l.2 i).1
    (x.fan.ridge_bound l.1 l.2 i).2

end Finish
end
end Bloom.Plan.MeshCert
