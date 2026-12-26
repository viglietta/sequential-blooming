import Blooming.RealizeFans

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

open Cert.Ref.Panel (U)

def middle (v : Point) := turn (arm v) (smallTurn v) (U v .c)

theorem nonopposite {n : V} (e : Spatial.sq n = 1) (a : V) (t : ℝ) :
    1 + dot n (turn a t n) ≠ 0 := by
  let p := turn a t n
  have k : Spatial.sq p = 1 := (Spatial.norm (cayley ..)).trans e
  have pol : Spatial.sq (p+n) = Spatial.sq p + Spatial.sq n + 2 * dot n p := by
    simp [Spatial.sq,dot]; ring
  change 1 + dot n p ≠ 0
  intro t0
  have h : p+n = 0 := sq_zero (by linarith only [pol,e,k,t0])
  have b : p-n = t • cross a (p+n) := cayley ..
  rw [h,show cross a 0 = 0 by simp [cross],smul_zero,sub_eq_zero] at b
  rw [b,show dot n n = 1 from e] at t0
  norm_num at t0

theorem child_one (box : Cert.Brackets bounds v) : Spatial.sq (U v .c) = 1 := by
  rw [Panel.rawChild];exact dir_unit (Panel.face_sign box).2.2.2.1

theorem middle_one (box : Cert.Brackets bounds v) : Spatial.sq (middle v) = 1 :=
  (Spatial.norm (cayley ..)).trans (child_one box)

theorem middle_perp : dot (middle v) (arm v) = 0 := by
  rw [middle,dot_swap,axis_component,dot_swap]
  exact Panel.perpendicular v

theorem finish_middle (box : Cert.Brackets bounds v) :
    turn (arm v) (betaTurn v) (middle v) = U v .C := by
  have e := full box (U v .c)
  rw [one_mul,one_mul] at e
  have h : reachTurn v 3 = fullTurn v := by
    change ((1:Int):ℝ)*fullTurn v = fullTurn v
    rw [Int.cast_one,one_mul]
  rw [h] at e
  exact e.trans (by rw [Panel.rawChild]; exact Panel.c_end box)

theorem halves (box : Cert.Brackets bounds v) :
    (vector (middle v) (U v .C) = betaTurn v • arm v ∧ 1 + dot (middle v) (U v .C) ≠ 0) ∧
    (vector (U v .c) (middle v) = smallTurn v • arm v ∧ 1 + dot (U v .c) (middle v) ≠ 0) := by
  constructor
  · rw [← finish_middle box]
    have a := nonopposite (middle_one box) (arm v) (betaTurn v)
    exact ⟨restore_axis (middle_one box) middle_perp a,a⟩
  · have a := nonopposite (child_one box) (arm v) (smallTurn v)
    exact ⟨restore_axis (child_one box) (Panel.perpendicular v) a,a⟩

theorem Data.spine_axis (D : Data) {j : Flag} (e : j = .V ∨ j = .Q) :
    (D.body.hinge (D.index j)).w =
      vector (D.plane (some j)) (D.plane (Pattern.parentFlag j)) := by
  have g : j ≠ .guard := by rcases e with rfl|rfl <;> decide
  change vector (D.body.plane _) (D.body.plane (D.body.tree.parent (D.index j))) = _
  rw [D.table.fixed,Data.index,Pattern.tree_parent,Pattern.parent,ite_eq_right g]
  rfl

theorem Legacy.fan (h : Legacy ℱ F v) (box : Cert.Brackets bounds v)
    (ends : ∀ j ∈ [26,27,28,29], Tendsto (fun i => (F i).node j) ℱ (𝓝 (atCorner v j)))
    (split : Tendsto (fun i => (F i).plane (some .V)) ℱ (𝓝 (middle v)))
    (child : Tendsto (fun i => (F i).plane (some .Q)) ℱ (𝓝 (U v .c)))
    (tiny : Tendsto (fun i => budget (F i).body (F i).tail) ℱ (𝓝 0)) : Fan ℱ F v := by
  refine ⟨h.limit box,ends,?_,tiny⟩
  intro j e
  simp only [Data.spine_axis _ e]
  obtain ⟨⟨l,m⟩,⟨s,q⟩⟩ := halves box
  rcases e with rfl|rfl
  · have C : Tendsto (fun i => (F i).plane (some .C)) ℱ (𝓝 (U v .C)) :=
      h.corners.normal box (f:=.C) (by decide)
    have u := tend_vector split C m
    rw [l] at u
    exact u
  · have u := tend_vector child split q
    rw [s] at u
    exact u

end
end Bloom.Realize
