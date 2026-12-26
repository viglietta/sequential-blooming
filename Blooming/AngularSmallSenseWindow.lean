import Blooming.AngularSmallSenseVertices
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

theorem Box.length (b : Box X) :
    1600 ≤ r X 4 - r X 6 ∧ r X 4 - r X 6 ≤ 1800 := by
  constructor <;> linarith only [b.tip,b.origin]

theorem Box.near (b : Box X) : 0 ≤ ratio X ∧ ratio X ≤ 1/4 := by
  have p : 0 < r X 4 - r X 6 := by linarith only [b.length]
  rw [ratio,div_le_iff₀ p,le_div_iff₀ p]
  constructor <;> linarith only [b.length,b.high,abs_le.mp b.line]

theorem Box.widths (b : Box X) : -90 ≤ r X 28 - r X 6 ∧ r X 28 - r X 6 ≤ -55 := by
  constructor <;> linarith only [b.root,b.origin]

theorem Box.size (b : Box X) : 85 ≤ dot (side X) (pos X 28 - pos X 6) ∧
    dot (side X) (pos X 28 - pos X 6) ≤ 140 := by
  rw [sideAt]
  change 85 ≤ d X 28 - d X 6 - ratio X * (r X 28 - r X 6) ∧ _ ≤ _
  constructor <;> linarith only [b.width,abs_le.mp b.line,b.near,
    mul_le_mul_of_nonneg_left b.widths.1 b.near.1,
    mul_le_mul_of_nonneg_left b.widths.2 b.near.1]

def tri (b : Box X) : PhysicalLock.Triangle (body X) (W X) where
  u := pos X 6
  v := pos X 4
  w := pos X 28
  first := W6 X
  second := W4 X
  third := W28 X
  along := R X
  side := side X
  base := by
    rw [sideAt]
    change d X 4 - d X 6 - ratio X * (r X 4 - r X 6) = 0
    have e : 0 < r X 4-r X 6 := by linarith only [b.length]
    rw [ratio,div_mul_cancel₀ _ e.ne',sub_self]
  length := by
    rw [dot_minus]
    change 0 < r X 4 - r X 6
    linarith only [b.length]
  width := lt_of_lt_of_le (by norm_num) b.size.1

def Spot (X : Sample) (P : V) :=
  (922 ≤ dot (R X) P ∧ dot (R X) P ≤ 932) ∧
  (22 ≤ dot (D X) P ∧ dot (D X) P ≤ 26)

theorem Spot.near {P : V} (a : Spot X P) (b : Box X) :
    (10 ≤ (tri b).z P ∧ (tri b).z P ≤ 40) ∧ (8 ≤ (tri b).g P ∧ (tri b).g P ≤ 30) := by
  have k : 10 ≤ dot (R X) P - r X 6 ∧ dot (R X) P - r X 6 ≤ 40 := by
    constructor <;> linarith only [a.1,b.origin]
  refine ⟨by simpa only [PhysicalLock.Triangle.z,tri,dot_minus] using k,?_⟩
  change 8 ≤ dot (side X) (P-pos X 6) ∧ dot (side X) (P-pos X 6) ≤ 30
  rw [sideAt]
  constructor <;> linarith only [a.2,abs_le.mp b.line,b.near,
    mul_le_mul_of_nonneg_left k.1 b.near.1,mul_le_mul_of_nonneg_left k.2 b.near.1]

def Far (X : Sample) (P : V) := |dot (R X) P| ≤ 20000 ∧ |dot (D X) P| ≤ 20000

theorem Far.bound {P : V} (a : Far X P) (b : Box X) :
    |(tri b).z P| ≤ 100000 ∧ |(tri b).g P| ≤ 100000 := by
  have k : |dot (R X) P-r X 6| ≤ 22000 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp a.1,b.origin]
  refine ⟨?_,?_⟩
  · change |dot (R X) (P-pos X 6)| ≤ _
    rw [dot_minus]
    exact k.trans (by norm_num)
  change |dot (side X) (P-pos X 6)| ≤ _
  rw [sideAt,abs_le]
  constructor <;> linarith only [abs_le.mp a.2,abs_le.mp b.line,b.near,
    mul_le_mul_of_nonneg_left (abs_le.mp k).1 b.near.1,
    mul_le_mul_of_nonneg_left (abs_le.mp k).2 b.near.1]

end Local
end
end Bloom.Angular.Sense
