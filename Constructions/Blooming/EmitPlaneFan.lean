import Blooming.EmitPlaneLimits

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Compact.Emit
open Target (PointQ)
open Cert.Ref.Axes (Group)
noncomputable section

open Cert.Ref.Axes (Slot Data rank same perturb base10 domain near tick val A B C)
open Cert (Brackets grid Box)

def Triangle (p : Probe) := ∀ i, perturb i = false → (near i).Holds ((p i:ℝ) * grid)

def middle : Probe := fun i => (tick i:ℚ) / 10^9

theorem triangle : Triangle middle := by
  intro i _
  simp only [middle,near,Box.Holds,grid]
  push_cast
  norm_num
  constructor <;> linarith

def realData (d : Probe) : Data := fun i => (d i:ℝ)

private theorem fits_one {g : Group} (i : Slot) (a : perturb i = true)
    (q : ℚ) (u : 0 ≤ (q:ℝ)) (v : (q:ℝ) ≤ 1/10000) :
    (domain g i).Holds ((((base10 g i:ℚ)/10 + q:ℚ):ℝ) * grid) := by
  simp only [domain,a,ite_true,Box.Holds,grid]
  push_cast
  norm_num
  constructor <;> linarith

theorem fits {p : Probe} (t : Triangle p) (x : Hit) :
    Brackets (domain (groupAt x)) (realData (pointData p x)) := by
  intro i
  cases i with
  | a => exact fits_one .a rfl (extraL x) (limits_l x).1 (by linarith only [(limits_l x).2,tiny x.1])
  | b => exact fits_one .b rfl (rise x) (rise_limits x).1 (rise_limits x).2
  | c => exact fits_one .c rfl (extraU x) (limits_u x).1 (by linarith only [(limits_u x).2,tiny x.1])
  | px => exact t .px rfl
  | py => exact t .py rfl
  | rx => exact t .rx rfl
  | ry => exact t .ry rfl
  | tx => exact t .tx rfl
  | ty => exact t .ty rfl

theorem together (p : Probe) (x y : Hit) :
    Cert.Ref.Axes.same (realData (pointData p x)) (realData (pointData p y)) := by
  intro i e
  cases i <;> first | rfl | contradiction

def fan (v : Fixed) {c : ℚ} (h : 0 < c) (k : c ≤ 1) {p : Probe} (t : Triangle p) :
    Envelope.Fan (size v) where
  group i := groupAt ⟨v,i⟩
  data i := realData (pointData p ⟨v,i⟩)
  coeff i := (step c v:ℝ)^4 * price ⟨v,i⟩
  pos i := mul_pos (pow_pos (small h k v).pos 4) (positive _)
  δ := spacing v
  positive := gap_pos v
  tiny := tiny v
  fits i := fits t _
  common i j := together p _ _
  seq i j e := by
    rcases group_order v i j e with a|a
    · exact .inl a
    refine .inr ⟨a,?_,?_,?_⟩
    · simp only [realData,pointData,a,Rat.cast_add,add_sub_add_left_eq_sub]
      exact rise_gap v i j e
    · simp only [realData,pointData,a,Rat.cast_add,add_sub_add_left_eq_sub]
      rw [abs_le]
      constructor <;> linarith only [limits_l ⟨v,i⟩,limits_l ⟨v,j⟩]
    · simp only [realData,pointData,a,Rat.cast_add,add_sub_add_left_eq_sub]
      rw [abs_le]
      constructor <;> linarith only [limits_u ⟨v,i⟩,limits_u ⟨v,j⟩]

end
end Bloom.Plan.EmitPlane.Instrument
