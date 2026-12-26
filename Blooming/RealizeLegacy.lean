import Blooming.RealizeSupports
namespace Bloom.Realize
noncomputable section
open Trace (Flag)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (relative U W)
open PhysicalTest (Point)

variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

theorem tend_vector {a b : α → V} {x y : V} (l : Tendsto a ℱ (𝓝 x)) (u : Tendsto b ℱ (𝓝 y))
    (ne : 1 + dot x y ≠ 0) :
    Tendsto (fun i => vector (a i) (b i)) ℱ (𝓝 (vector x y)) :=
  ((tendsto_const_nhds.add (tend_dot l u)).inv₀ ne).smul (tend_cross l u)

theorem divisor_positive (box : Cert.Brackets bounds v) (f : Face) :
    0 < 1 + dot (U v f) (U v (parent f)) := by
  have h : 0 < ((1:Int):ℝ) + dot (U v f) (U v (parent f)) :=
    (Cert.Ref.support Cert.realRoot box f (by cases f <;> decide)).2.1
  rwa [Int.cast_one] at h

def prototype (j : Option Flag) := (j.map oldFace).getD .H
def ordinary (j : Option Flag) := ∀ i, j = some i → used i

theorem edges {j : Flag} (h : used j) :
    ordinary (Pattern.parentFlag j) ∧
      (j ≠ .R → prototype (Pattern.parentFlag j) = parent (oldFace j)) := by
  cases j <;> simp [ordinary,prototype,oldFace,Pattern.parentFlag,parent,path,used] at h ⊢

theorem Data.axis (D : Data) {j : Flag} (h : used j) :
    (D.body.hinge (D.index j)).w =
      vector (D.plane (some j)) (D.plane (Pattern.parentFlag j)) := by
  have g : j ≠ .guard := by intro e;subst j;exact (by decide : ¬used .guard) h
  change vector (D.body.plane _) (D.body.plane (D.body.tree.parent (D.index j))) = _
  rw [D.table.fixed,Data.index,Pattern.tree_parent,Pattern.parent,ite_eq_right g]
  rfl

structure Legacy (ℱ : Filter α) (F : α → Data) (v : Point) : Prop where
  corners : Corners ℱ F v
  split : Tendsto (fun i => (F i).node 24) ℱ (𝓝 (relative v 17))
  root : Tendsto (fun i => (F i).plane (some .P)) ℱ (𝓝 (U v .P))
  strip : Tendsto (fun i => (F i).plane (some .R)) ℱ (𝓝 (U v .P))

namespace Legacy
variable (h : Legacy ℱ F v) (box : Cert.Brackets bounds v)
include h box

theorem normal {j : Option Flag} (e : ordinary j) :
    Tendsto (fun i => (F i).plane j) ℱ (𝓝 (U v (prototype j))) := by
  cases j with
  | none => exact h.corners.normal box (f:=.H) (by decide)
  | some i =>
    have a := e i rfl
    by_cases u : i = .P
    · subst i;exact h.root
    by_cases z : i = .R
    · subst i;exact h.strip
    have m : main (oldFace i) := by
      cases i <;> first | decide | contradiction
    have f := h.corners.normal box m
    rwa [old_of_used a z] at f

theorem limit : Limit ℱ F v := by
  refine ⟨h.corners,h.split,?_⟩
  intro j u
  have y := h.normal box (j:=some j) (by simp [ordinary,u])
  have z := h.normal box (edges u).1
  simp only [Data.axis _ u]
  by_cases e : j = .R
  · subst j
    have w : vector (U v .P) (U v .P) = 0 := by rw [vector,cross_self,smul_zero]
    have k : 1 + dot (U v .P) (U v .P) ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (nonneg _)).ne'
    have m := tend_vector h.strip h.root k
    rw [w] at m
    exact m
  · rw [(edges u).2 e] at z
    rw [axisLimit,ite_eq_right e,Panel.w_pt]
    exact tend_vector y z (divisor_positive box _).ne'

theorem order : ∀ᶠ i in ℱ, Order (F i) := (h.limit box).order box

end Legacy
end
end Bloom.Realize
