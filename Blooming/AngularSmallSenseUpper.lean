import Blooming.AngularSmallSenseUpperLimit
import Blooming.PhysicalLockCurve
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Plan.MeshCert.Contact (high)
variable (X : Sample) (p : PhysicalTest.Point) (s : Fin (dim X) → Time)

def upperRay (b : UpperBox X) : Ray (body X) s where
  a := W X
  b := B X
  distinct := BW X
  x := pos X 4
  y := pos X 6
  first := W4 X
  second := W6 X
  scale := -1
  triangle := top X p b

def viewed (j : ℕ) := (body X).world s (W X) (pos X j)
def height (j : ℕ) := Trial.sensor p (viewed X s j)
def shade (j : ℕ) := Trial.edge p (viewed X s j)
def axisZ (j : ℕ) := 4230 - (viewed X s j).2.2
def tilt := -shade X p s 6 / height X p s 6

theorem mapped (op : s (high X) = time.finish) (j : ℕ) :
    out X ((body X).relative s (W X) (B X) (pos X j)) = viewed X s j := by
  have e : X.specimen.body.tree.parent (high X) = 0 := by
    rw [X.specimen.table.fixed,Plan.MeshCert.Contact.high,Realize.Data.index,tree_parent];rfl
  suffices a : ∀ q, out X q = place X.specimen.body s (high X).succ q from
    (a _).trans (Solid.common (body X) s (W X) (B X) (pos X j))
  intro q
  have a (u : Fin (X.specimen.n+16) → Time) (k : u (high X) = time.finish) :
      out X q = place X.specimen.body u (high X).succ q := by
    rw [place_step,e,k,place,X.specimen.body.tree.root]
    rfl
  exact a s op

theorem height_eq (op : s (high X) = time.finish) (b : UpperBox X) (j : ℕ) :
    (upperRay X p s b).q (pos X j) = height X p s j := by
  change -1 * (dot ((body X).plane (B X)) ((body X).relative s (W X) (B X) (pos X j)) -
    (body X).offset (B X)) = _
  rw [lifted_height X p,mapped X s op]
  rfl

theorem shade_eq (op : s (high X) = time.finish) (b : UpperBox X) (j : ℕ) :
    (upperRay X p s b).g (pos X j) = shade X p s j := by
  change score X p ((body X).relative s (W X) (B X) (pos X j)) = _
  rw [score_eq,mapped X s op]
  rfl

theorem axial_eq (op : s (high X) = time.finish) (b : UpperBox X) (j : ℕ) :
    atPoint (upperRay X p s b) (top X p b).z (pos X j) = axisZ X s j := by
  change along X ((body X).relative s (W X) (B X) (pos X j)) = _
  rw [along_eq,mapped X s op]
  rfl

theorem tilt_eq (op : s (high X) = time.finish) (b : UpperBox X) :
    (upperRay X p s b).C = tilt X p s := by
  change -(upperRay X p s b).g (pos X 6) / (upperRay X p s b).q (pos X 6) = _
  rw [height_eq X p s op,shade_eq X p s op]
  rfl

structure UpperSite : Prop where
  opened : s (high X) = time.finish
  positive : 1 ≤ height X p s 6
  near : 1200 ≤ axisZ X s 4 ∧ axisZ X s 4 ≤ 2000
  side : |shade X p s 4| ≤ 1
  far : |axisZ X s 6| ≤ 100000
  wide : |shade X p s 6| ≤ 100000

variable {X p s}

theorem UpperSite.patch (u : UpperSite X p s) (large : 2000000000 ≤ L) (b : UpperBox X) :
    Patch L (upperRay X p s b) := by
  have i : 1 ≤ L * (upperRay X p s b).q (pos X 6) := by
    rw [height_eq X p s u.opened]
    exact (by linarith only [large] : 1 ≤ L).trans
      (le_mul_of_one_le_right (by linarith only [large]) u.positive)
  have j : |score X p (pos X 18)| ≤ 140 := by rw [abs_le];constructor <;> linarith only [b.top X p]
  have k : |along X (pos X 1)| ≤ 3100 := by rw [abs_le];constructor <;> linarith only [b.length X]
  apply Rim.patch _ large i (b.side X) j k
  · have a := u.near
    have z := u.side
    rw [←axial_eq X p s u.opened b] at a
    rw [←shade_eq X p s u.opened b] at z
    exact Rim.upper a z (b.side X) (b.top X p) (b.length X)
  · exact (congrArg abs (axial_eq X p s u.opened b 6)).trans_le u.far
  · exact (congrArg abs (shade_eq X p s u.opened b 6)).trans_le u.wide

theorem UpperSite.upper (u : UpperSite X p s) (h : Fine c L)
    (large : 2000000000 ≤ L) (b : UpperBox X)
    (tiny : -height X p s 4 ≤ sizeError c X.input L) :
    Upper (body X) s (height X p s 4) (shade X p s 4) (tilt X p s) := by
  rw [←height_eq X p s u.opened b] at tiny ⊢
  rw [←shade_eq X p s u.opened b,←tilt_eq X p s u.opened b]
  exact (u.patch large b).upper h X.input tiny

end Local
end
end Bloom.Angular.Sense
