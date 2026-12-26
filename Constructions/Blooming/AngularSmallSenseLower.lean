import Blooming.AngularSmallSenseWindow
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

def lowerRay (b : Box X) (s : Fin (dim X) → Time) {P : V}
    (e : (body X).onFace (A X) P) (gain : ℝ) : Ray (body X) s where
  a := A X
  b := W X
  distinct := WA X
  x := P
  y := pos X 0
  first := e
  second := a0 X
  scale := gain
  triangle := tri b

structure LowerSite (X : Sample) (s : Fin (dim X) → Time) (P : V) (gain : ℝ) : Prop where
  near : Spot X ((body X).relative s (A X) (W X) P)
  far : Far X ((body X).relative s (A X) (W X) (pos X 0))
  positive : 1 ≤ gain * (body X).signed s (A X) (W X) (pos X 0)

theorem LowerSite.lower {P : V} {s : Fin (dim X) → Time} {g : ℝ}
    (z : LowerSite X s P g) (h : Fine c L) (large : 2000000000 ≤ L)
    (b : Box X) (e : (body X).onFace (A X) P)
    (small : -(g * (body X).signed s (A X) (W X) P) ≤ sizeError c X.input L) :
    Lower (body X) s (g * (body X).signed s (A X) (W X) P) := by
  let a := lowerRay b s e g
  have f : 1 ≤ L*a.q a.y :=
    h.large.trans (le_mul_of_one_le_right (by linarith only [h.large]) z.positive)
  have i : |(tri b).z (pos X 28)| ≤ 2500 := by
    simp only [tri,PhysicalLock.Triangle.z,dot_minus,abs_le]
    change -2500 ≤ r X 28 - r X 6 ∧ r X 28 - r X 6 ≤ 2500
    constructor <;> linarith only [b.widths]
  have w : |(tri b).g (pos X 28)| ≤ 140 :=
    abs_le.mpr ⟨(by norm_num : (-140:ℝ) ≤ 85).trans b.size.1,b.size.2⟩
  have k : 1600 ≤ (tri b).z (pos X 4) ∧ (tri b).z (pos X 4) ≤ 1800 := by
    simp only [tri,PhysicalLock.Triangle.z,dot_minus]
    exact b.length
  have u : |(tri b).z (pos X 4)| ≤ 3100 := by rw [abs_le];constructor <;> linarith only [k]
  have l := z.near.near b
  have j := z.far.bound b
  have v : -90 ≤ (tri b).z (pos X 28) ∧ (tri b).z (pos X 28) ≤ -55 := by
    simp only [tri,PhysicalLock.Triangle.z,dot_minus]
    exact b.widths
  have patch : Patch L a := Rim.patch a large f i w u
    (Rim.lower l.1 l.2 v b.size k.1) j.1 j.2
  have int : Interior L a :=
    Rim.stable ((by norm_num : (1:ℝ) ≤ 8).trans l.2.1) (j.2.trans (by norm_num)) large
  exact patch.lower h X.input small int

end Local
end
end Bloom.Angular.Sense
