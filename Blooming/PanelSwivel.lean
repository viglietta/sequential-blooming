import Blooming.CornerFinishSlopes
import Blooming.CornerFinishExit
import Blooming.CornerStartSeparate
import Blooming.PanelTipTransfer

namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

def pole := pt truth Cert.Ref.F
theorem unit : Spatial.sq pole = 1 := Cert.Ref.Panel.unitF _
def speed (x : Sample) (j : Flag) :=
  dot pole ((Finish.body x).hinge (x.specimen.index j)).w

def joint (x : Sample) (a b : ℝ) : V :=
  ((4230*(E x*a*b) + E x*(1-a)*(1-b)/(x.seed.cScale:ℝ))/1215,E x*a*b,0)

private theorem on_front (o : Order x) (a b : ℝ) :
    dot (Past.Front x) (joint x a b) = -E x*(1-a)*(1-b) := by
  rw [at_front]
  have t : real EmitPlane.Support.fixedC.1 = ((-1215,4230,-162) : V) := by
    norm_num [real,EmitPlane.Support.fixedC]
  rw [t]
  have p := o.scale
  simp only [joint,dot]
  field_simp
  ring

theorem on_base (x : Sample) (a b : ℝ) :
    dot Start.H (joint x a b) = -(E x*a*b) := by simp [Start.H,joint,dot]

theorem joint_on (o : Order x) (a b : ℝ) :
    form x a (joint x a b) = 0 ∧ form x b (joint x a b) = 0 := by
  simp only [form,on_front o,on_base]
  constructor <;> ring

theorem axial {a b : V} (p : Thin a) (q : Thin b) :
    vector a b = dot pole (vector a b) • pole := by
  have t {v : V} (r : Thin v) : dot v pole = 0 := by
    rw [pole,(Blend.plane_vectors _).1,dot_right]
    exact mul_eq_zero_of_right _ r
  have s := decompose unit (vector a b)
  rwa [anti pole,axis_of_faces (t p) (t q),neg_zero,
    show cross 0 pole = 0 by simp [cross],add_zero] at s

def Turns (x : Sample) (j : Flag) (z : V) :=
  ∀ t p, ((Finish.body x).hinge (x.specimen.index j)).act t p =
    z + turn pole (t*speed x j) (p-z)

theorem turns {j : Flag} {z : V} (a : Thin (unitF x j))
    (b : Thin ((Finish.body x).plane ((Finish.body x).tree.parent (x.specimen.index j))))
    (p : dot (unitF x j) z = (Finish.body x).offset (x.specimen.index j).succ)
    (q : dot ((Finish.body x).plane ((Finish.body x).tree.parent (x.specimen.index j))) z =
      (Finish.body x).offset ((Finish.body x).tree.parent (x.specimen.index j))) :
    Turns x j z := by
  intro t y
  have e : ((Finish.body x).hinge (x.specimen.index j)).w = speed x j • pole := axial a b
  apply sub_eq_iff_eq_add'.mp
  conv => lhs; rhs; rw [←(Finish.body x).fixes (x.specimen.index j) z p q t]
  rw [Hinge.act,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,e,turn_scale]

theorem aroundR (o : Order x) : Turns x .R (joint x (R x) (P x)) := by
  apply turns (rowR x).thin
  · rw [show x.specimen.index .R = idxR x from rfl,parentR]
    exact (rowP x).thin
  · apply sub_eq_zero.mp
    rw [unitF,based _ _ (.inr rfl)]
    exact mul_eq_zero_of_right _ (joint_on o _ _).1
  rw [show x.specimen.index .R = idxR x from rfl,parentR,idxP]
  apply sub_eq_zero.mp
  rw [based _ _ (.inl rfl)]
  exact mul_eq_zero_of_right _ (joint_on o _ _).2

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
