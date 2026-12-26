import Blooming.AngularSmallSenseOpenB
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Cert.Ref.PanelB (P E)
open Plan.MeshCert.Contact (high openB evaluated)

variable (X : Sample) (p : PhysicalTest.Point)

structure UpperBox (X : Sample) : Prop where
  endZ : 1190 ≤ (pos X 1).2.2 ∧ (pos X 1).2.2 ≤ 1270
  highZ : 2200 ≤ (pos X 18).2.2 ∧ (pos X 18).2.2 ≤ 2260
  highY : 99 ≤ (pos X 18).2.1 ∧ (pos X 18).2.1 ≤ 101

private theorem numeric {y z : ℝ} (h : 99 ≤ y ∧ y ≤ 101) (r : 2200 ≤ z ∧ z ≤ 2260) :
    60 ≤ 229 * Real.sqrt 5 * (30*y+z-4230) / ((450+2*Real.sqrt 5)*Real.sqrt 229) ∧
    229 * Real.sqrt 5 * (30*y+z-4230) / ((450+2*Real.sqrt 5)*Real.sqrt 229) ≤ 90 := by
  have p : 0 < (450+2*Real.sqrt 5)*Real.sqrt 229 := by positivity
  have a : 22/10 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 23/10 := by
    constructor <;> nlinarith only [Real.sqrt_nonneg (5:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have b : 15 ≤ Real.sqrt 229 ∧ Real.sqrt 229 ≤ 16 := by
    constructor <;> nlinarith only [Real.sqrt_nonneg (229:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 229)]
  rw [le_div_iff₀ p,div_le_iff₀ p]
  have l : 940 ≤ 30*y+z-4230 := by linarith only [h,r]
  have u : 30*y+z-4230 ≤ 1060 := by linarith only [h,r]
  have j : 22/10 * 940 ≤ Real.sqrt 5*(30*y+z-4230) := mul_le_mul a.1 l (by norm_num) (by positivity)
  have k : Real.sqrt 5*(30*y+z-4230) ≤ 23/10 * 1060 := mul_le_mul a.2 u (by linarith only [l]) (by norm_num)
  have z₁ := mul_le_mul a.1 b.1 (by norm_num) (by positivity)
  have z₂ := mul_le_mul a.2 b.2 (by positivity) (by norm_num)
  constructor <;> linarith only [b,j,k,z₁,z₂]

theorem UpperBox.top (b : UpperBox X) : 60 ≤ score X p (pos X 18) ∧ score X p (pos X 18) ≤ 90 := by
  rw [score_eq]
  change 60 ≤ Cert.Ref.PanelB.g p ((body X).lift (high X) _) ∧
    Cert.Ref.PanelB.g p ((body X).lift (high X) _) ≤ 90
  rw [openB (x:=X) (B18 X),evaluated]
  exact numeric b.highY b.highZ

theorem UpperBox.length (b : UpperBox X) :
    2900 ≤ along X (pos X 1) ∧ along X (pos X 1) ≤ 3100 := by
  rw [along_eq,out,openB (x:=X) (B1 X)]
  change 2900 ≤ 4230 - (pos X 1).2.2 ∧ 4230 - (pos X 1).2.2 ≤ 3100
  constructor <;> linarith only [b.endZ]

theorem UpperBox.side (b : UpperBox X) : |along X (pos X 18)| ≤ 2500 := by
  rw [along_eq,out,openB (x:=X) (B18 X)]
  change |4230 - (pos X 18).2.2| ≤ _
  rw [abs_le]
  constructor <;> linarith only [b.highZ]

def top (b : UpperBox X) : PhysicalLock.Triangle (body X) (B X) where
  u := pos X 0
  v := pos X 1
  w := pos X 18
  first := B0 X
  second := B1 X
  third := B18 X
  along := back X (0,0,-1)
  side := back X (vector p)
  base := score_zero X p (B1 X)
    (vertex X 1 (f:=label .a) List.mem_cons_self)
  length := lt_of_lt_of_le (by norm_num) (b.length X).1
  width := lt_of_lt_of_le (by norm_num) (b.top X p).1

end Local
end
end Bloom.Angular.Sense
