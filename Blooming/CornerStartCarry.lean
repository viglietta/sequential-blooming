import Blooming.CornerStartForms

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

variable {x : Sample}
open Angular.Fan (normal endNormal)

def Guard (x : Sample) (y : V) := (body x).onFace (idxW x).succ y
def raised (x : Sample) (y : V) := (body x).lift (idxW x) y
variable {y : V}

theorem Guard.radial (h : Guard x y) : 830 ≤ dot (r x) y := by
  have f := (graph x).feasible x.valid.signs h.1
  have a := f.data (N x) le_rfl
  have e := ((graph x).guard.eq.mp (onRaw x (j:=W) h))
  rw [endNormal,dot_swap,dot_plus,dot_right] at e
  have k := Angular.Fan.affine x.axes x.fan (N x) le_rfl y
  change dot y x.axes.S ≤ _ at a
  rw [r,dot_swap]
  have pos : 0 < tiny x := x.profile.small.pos
  apply le_of_mul_le_mul_left _ pos
  linarith only [e,k,a]

theorem parentW (x : Sample) :
    (body x).tree.parent (idxW x) = number (F (N x) le_rfl) := by
  rw [x.valid.table.fixed,idxW,tree_parent];rfl

theorem Guard.graphHeight (h : Guard x y) :
    dot (s x) (raised x y) =
      x.fan.height (N x) (dot (r x) (raised x y)) (dot (d x) (raised x y)) := by
  have q := (body x).lifts_plane (idxW x) y h.2
  rw [parentW,x.valid.signs.plane_eq,x.valid.signs.offset_eq,Raw.plane_dot,Raw.level] at q
  have t := ((graph x).panel (N x) le_rfl).eq.mp
    (mul_left_cancel₀ (x.valid.signs.factor_pos _).ne' q)
  change dot _ (raised x y) = _ at t
  rw [dot_swap] at t
  rw [s,r,d,dot_swap,dot_swap x.axes.R,dot_swap x.axes.D]
  linarith only [t,Angular.Fan.affine x.axes x.fan _ le_rfl (raised x y)]

theorem inward {i : Face (N x)} (q : Near x (real ((raw x).normal i))) :
    0 ≤ dot (d x) ((body x).plane (number i)) +
      x.slope * dot (s x) ((body x).plane (number i)) := by
  rw [x.valid.signs.plane_eq]
  have e := mul_nonneg (x.valid.signs.factor_pos i).le q.inward
  rw [dot_swap,dot_swap (s x),Raw.plane_dot,Raw.plane_dot]
  rw [dot_swap (d x),dot_swap (s x)] at e
  linarith only [e]

private theorem preserves {d s a b y : V} {t z : ℝ}
    (p : 0 ≤ t) (h : 0 ≤ dot d y + z*dot s y)
    (q : 0 ≤ dot d a + z*dot s a) (g : 0 ≤ dot d b + z*dot s b) :
    0 ≤ dot d (y+t • (a+b)) + z*dot s (y+t • (a+b)) := by
  simp only [dot_plus,dot_right]
  linarith only [h,mul_nonneg p (add_nonneg q g)]

private theorem stays {j : Nat} {b : Solid j} {i : Fin j} {a s : V} {u : ℝ}
    (h : b.onFace i.succ y)
    (q : 0 ≤ dot a (b.plane i.succ) + u * dot s (b.plane i.succ))
    (l : 0 ≤ dot a (b.plane (b.tree.parent i)) + u * dot s (b.plane (b.tree.parent i)))
    (o : 0 ≤ dot a y + u * dot s y) :
    0 ≤ dot a (b.lift i y) + u * dot s (b.lift i y) := by
  rw [Solid.chord h]
  exact preserves (div_nonneg (sub_nonneg.mpr (h.1 _)) (b.adjacent i).le) o q l

theorem Guard.inward (h : Guard x y) (b : Thin x) :
    0 ≤ dot (d x) (raised x y) + x.slope * dot (s x) (raised x y) := by
  refine stays (b:=body x) (i:=idxW x) h ?_ ?_ ?_
  · exact Start.inward (x:=x) (i:=W) b.near_w
  · rw [parentW];exact Start.inward (x:=x) (i:=F (N x) le_rfl) (near_panel x _ _)
  · rw [dot_swap,dot_swap (s x)]
    exact ((graph x).feasible x.valid.signs h.1).side

theorem graphUpper {j : Nat} (f : Mesh.Frame j) {a b : ℝ} (h : 792 ≤ a) :
    f.height j a b ≤ f.mass*b := by
  have p (l : Nat) : f.height l a b ≤ Mesh.sumTo f.β l * b := by
    induction l with
    | zero => simp [Mesh.Frame.height,Mesh.sumTo]
    | succ l ih =>
      unfold Mesh.Frame.height at *
      rw [Mesh.sumTo,Mesh.sumTo,add_mul]
      refine add_le_add ih ?_
      split
      next g =>
        let i : Fin j := ⟨l,g⟩
        have z : 0 ≤ f.D a i := by
          rw [f.line]
          exact mul_nonneg (sub_nonneg.mpr ((f.band i).2.le.trans h))
            (by linarith only [f.inc i])
        exact mul_le_mul_of_nonneg_left (sub_le_self _ z) (f.pos i).le
      simp
  exact p _

end Start
end
end Bloom.Plan.MeshCert
