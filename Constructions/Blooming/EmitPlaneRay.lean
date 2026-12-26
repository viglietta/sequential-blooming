import Blooming.AngularSmallSenseUpper

namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Plan.MeshCert.Contact (high)
variable (X : Sample) (p : PhysicalTest.Point) (s : Fin (dim X) → Time)

theorem W22 : (body X).onFace (W X) (pos X 22) :=
  vertex X 22 (f:=Pattern.W) List.mem_cons_self

def upperRay22 (b : UpperBox X) : Ray (body X) s where
  a := W X
  b := B X
  distinct := BW X
  x := pos X 4
  y := pos X 22
  first := W4 X
  second := W22 X
  scale := -1
  triangle := top X p b

def tilt22 := -shade X p s 22 / height X p s 22

theorem height_eq22 (op : s (high X) = time.finish) (b : UpperBox X) (j : ℕ) :
    (upperRay22 X p s b).q (pos X j) = height X p s j := by
  change -1 * (dot ((body X).plane (B X)) ((body X).relative s (W X) (B X) (pos X j)) -
    (body X).offset (B X)) = _
  rw [lifted_height X p,mapped X s op]
  rfl

theorem shade_eq22 (op : s (high X) = time.finish) (b : UpperBox X) (j : ℕ) :
    (upperRay22 X p s b).g (pos X j) = shade X p s j := by
  change score X p ((body X).relative s (W X) (B X) (pos X j)) = _
  rw [score_eq,mapped X s op]
  rfl

theorem axial_eq22 (op : s (high X) = time.finish) (b : UpperBox X) (j : ℕ) :
    atPoint (upperRay22 X p s b) (top X p b).z (pos X j) = axisZ X s j := by
  change along X ((body X).relative s (W X) (B X) (pos X j)) = _
  rw [along_eq,mapped X s op]
  rfl

theorem tilt_eq22 (op : s (high X) = time.finish) (b : UpperBox X) :
    (upperRay22 X p s b).C = tilt22 X p s := by
  change -(upperRay22 X p s b).g (pos X 22) / (upperRay22 X p s b).q (pos X 22) = _
  rw [height_eq22 X p s op,shade_eq22 X p s op]
  rfl

structure UpperSite22 : Prop where
  opened : s (high X) = time.finish
  positive : 1 ≤ height X p s 22
  near : 1200 ≤ axisZ X s 4 ∧ axisZ X s 4 ≤ 2000
  side : |shade X p s 4| ≤ 1
  far : |axisZ X s 22| ≤ 100000
  wide : |shade X p s 22| ≤ 100000

variable {X p s}

theorem UpperSite22.patch (u : UpperSite22 X p s) (large : 2000000000 ≤ L) (b : UpperBox X) :
    Patch L (upperRay22 X p s b) := by
  have i : 1 ≤ L * (upperRay22 X p s b).q (pos X 22) := by
    rw [height_eq22 X p s u.opened]
    exact (by linarith only [large] : 1 ≤ L).trans
      (le_mul_of_one_le_right (by linarith only [large]) u.positive)
  have j : |score X p (pos X 18)| ≤ 140 := by rw [abs_le];constructor <;> linarith only [b.top X p]
  have k : |along X (pos X 1)| ≤ 3100 := by rw [abs_le];constructor <;> linarith only [b.length X]
  apply Rim.patch _ large i (b.side X) j k
  · have a := u.near
    have z := u.side
    rw [←axial_eq22 X p s u.opened b] at a
    rw [←shade_eq22 X p s u.opened b] at z
    exact Rim.upper a z (b.side X) (b.top X p) (b.length X)
  · exact (congrArg abs (axial_eq22 X p s u.opened b 22)).trans_le u.far
  · exact (congrArg abs (shade_eq22 X p s u.opened b 22)).trans_le u.wide

theorem UpperSite22.upper (u : UpperSite22 X p s) (h : Fine c L)
    (large : 2000000000 ≤ L) (b : UpperBox X)
    (tiny : -height X p s 4 ≤ sizeError c X.input L) :
    Upper (body X) s (height X p s 4) (shade X p s 4) (tilt22 X p s) := by
  rw [←height_eq22 X p s u.opened b] at tiny ⊢
  rw [←shade_eq22 X p s u.opened b,←tilt_eq22 X p s u.opened b]
  exact (u.patch large b).upper h X.input tiny

end Local
end
end Bloom.Angular.Sense
