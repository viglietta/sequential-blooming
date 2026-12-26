import Blooming.EmitPlaneLift

namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

abbrev Key := Option Flag
abbrev Form := Spatial.V × ℝ
abbrev Table := Key → Form
abbrev Cov := Form →ₗ[ℝ] ℝ
abbrev Same := MeshCert.Scaled

theorem same (a : ℝ) : Same a a := ⟨1,zero_lt_one,(one_mul _).symm⟩
theorem then_same {a b c : ℝ} (u : Same a b) (v : Same b c) : Same a c := by
  obtain ⟨p,h,l⟩ := u
  obtain ⟨q,k,m⟩ := v
  exact ⟨p*q,mul_pos h k,by rw [l,m,mul_assoc]⟩

def change (s : Table) (i : Key) (r : Form) : Table :=
  fun j => if j = i then r else s j
def Allow (L : List Key) (s : Table) (i : Key) (r : Form) : Prop :=
  ∀ g : Cov, (∀ j ∈ L, j ≠ i → g (s j) = 0) → Same (g (s i)) (g r)

def d3 (x y z : Form) := dot x.1 (cross y.1 z.1)
def d4 (x y z t : Form) := -x.2*d3 y z t + y.2*d3 x z t -
    z.2*d3 x y t + t.2*d3 x y z
set_option maxHeartbeats 1500000
def co30 (y z : Form) : Cov where
  toFun x := d3 x y z
  map_add' _ _ := by simp [d3,dot,cross];ring
  map_smul' _ _ := by simp [d3,dot,cross];ring
def co31 (x z : Form) : Cov where
  toFun y := d3 x y z
  map_add' _ _ := by simp [d3,dot,cross];ring
  map_smul' _ _ := by simp [d3,dot,cross];ring
def co32 (x y : Form) : Cov where
  toFun z := d3 x y z
  map_add' _ _ := by simp [d3,dot,cross];ring
  map_smul' _ _ := by simp [d3,dot,cross];ring
@[simp] theorem rep301 (x z : Form) :
    d3 x x z = 0 := by simp [d3,dot,cross];ring
@[simp] theorem rep302 (x y : Form) :
    d3 x y x = 0 := by simp [d3,dot,cross];ring
@[simp] theorem rep312 (x y : Form) :
    d3 x y y = 0 := by simp [d3,dot,cross];ring
def co40 (y z t : Form) : Cov where
  toFun x := d4 x y z t
  map_add' _ _ := by simp [d4,d3,dot,cross];ring
  map_smul' _ _ := by simp [d4,d3,dot,cross];ring
def co41 (x z t : Form) : Cov where
  toFun y := d4 x y z t
  map_add' _ _ := by simp [d4,d3,dot,cross];ring
  map_smul' _ _ := by simp [d4,d3,dot,cross];ring
def co42 (x y t : Form) : Cov where
  toFun z := d4 x y z t
  map_add' _ _ := by simp [d4,d3,dot,cross];ring
  map_smul' _ _ := by simp [d4,d3,dot,cross];ring
def co43 (x y z : Form) : Cov where
  toFun t := d4 x y z t
  map_add' _ _ := by simp [d4,d3,dot,cross];ring
  map_smul' _ _ := by simp [d4,d3,dot,cross];ring
@[simp] theorem rep401 (x z t : Form) :
    d4 x x z t = 0 := by simp [d4,d3,dot,cross];ring
@[simp] theorem rep402 (x y t : Form) :
    d4 x y x t = 0 := by simp [d4,d3,dot,cross];ring
@[simp] theorem rep403 (x y z : Form) :
    d4 x y z x = 0 := by simp [d4,d3,dot,cross];ring
@[simp] theorem rep412 (x y t : Form) :
    d4 x y y t = 0 := by simp [d4,d3,dot,cross];ring
@[simp] theorem rep413 (x y z : Form) :
    d4 x y z y = 0 := by simp [d4,d3,dot,cross];ring
@[simp] theorem rep423 (x y z : Form) :
    d4 x y z z = 0 := by simp [d4,d3,dot,cross];ring

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
