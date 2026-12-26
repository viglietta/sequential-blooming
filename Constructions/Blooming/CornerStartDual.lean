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

def K (a : V) := dot a (cross H z)
def B (a b : V) := dot b (cross z a)
def C (a b : V) := dot b (cross a H)

structure Dual (a b : V) : Prop where
  pos : 0 < K a
  front : 0 < K b
  below : B a b < 0
  left : C a b < 0
  lift : K a * dot b (dir z + H) < B a b

theorem expand (a b y : V) :
    K a * dot b y = K b * dot a y + B a b * dot H y + C a b * dot z y := by
  simp only [K,B,C,dot,cross]
  ring

theorem Dual.low {a b y : V} (l : Dual a b) (m : dot a y = 0)
    (h : dot H y ≤ 0) (q : dot z y ≤ 0) : 0 ≤ dot b y := by
  apply nonneg_of_mul_nonneg_right _ l.pos
  rw [expand,m,mul_zero,zero_add]
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos l.below.le h)
    (mul_nonneg_of_nonpos_of_nonpos l.left.le q)

theorem Dual.avoid {a b y : V} (l : Dual a b) (m : dot a y ≤ 0)
    (h : dot H y ≤ 0) (q : dot z y = 0)
    (t : 0 ≤ dot b (y + (-dot H y) • (dir z + H))) : dot H y = 0 := by
  rw [dot_plus,dot_right] at t
  by_contra ne
  have g := mul_lt_mul_of_neg_right l.lift (lt_of_le_of_ne h ne)
  have u := mul_nonpos_of_nonneg_of_nonpos l.front.le m
  have e := expand a b y
  rw [q,mul_zero] at e
  linarith only [g,e,u,mul_nonneg l.pos.le t]

def corner (x : Sample) := x.ptAt 14

theorem htz (x : Sample) :
    dot H (corner x) = 0 ∧ dot z (corner x) = -(1/1000) ∧ dot (s x) (corner x) = 0 := by
  rw [←Hplane x,←Zplane x,←Qplane x,corner]
  have h := x.incident 14 (i:=Pattern.H) (by simp [core,fixed,corners])
  have q := x.incident 14 (i:=Pattern.label .Q) (by simp [core,fixed,corners])
  have w := x.incident 14 (i:=Pattern.label .Z) (by simp [core,fixed,corners])
  change dot _ _ = ((0:ℚ):ℝ) at h q
  change dot _ _ = ((-1/1000:ℚ):ℝ) at w
  simp only [Rat.cast_zero] at h q
  simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,neg_div] at w
  exact ⟨h,w,q⟩

theorem within {y : V} (h : (body x).contains y) :
    dot H y ≤ 0 ∧ dot z y ≤ -(1/1000) ∧ dot (s x) y ≤ 0 := by
  obtain ⟨g,q,t⟩ := htz x
  have u := x.valid.signs.contained y |>.mp h
  rw [←Hplane x,←Zplane x,←Qplane x]
  have w := u (Pattern.label .Z)
  change dot _ _ ≤ ((-1/1000:ℚ):ℝ) at w
  simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,neg_div] at w
  exact ⟨by rw [←Rat.cast_zero];exact u Pattern.H,w,
    by rw [←Rat.cast_zero]; exact u (Pattern.label .Q)⟩

theorem Dual.q_band (l : Dual (s x) (u x)) {y : V}
    (a : (body x).onFace (idxQ x).succ y) : 0 ≤ dot (u x) (y-corner x) := by
  obtain ⟨g,q,t⟩ := htz x
  obtain ⟨h,r,_⟩ := within (x:=x) a.1
  have e := onRaw x (j:=Pattern.label .Q) a
  change dot (s x) y = ((0:ℚ):ℝ) at e
  apply l.low <;> rw [dot_minus]
  · rw [e,t,Rat.cast_zero,sub_self]
  · rw [g,sub_zero];exact h
  · rw [q];exact sub_nonpos.mpr r

end Start
end
end Bloom.Plan.MeshCert
