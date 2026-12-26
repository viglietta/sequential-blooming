import Blooming.CornerBoxSeedModel

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Trace (Flag)
open Filter Topology
open Angular.Fan (Axes)
open Cert.Ref (bounds)
open Cert.Ref.Panel (relative U pt eval)
open Realize (prototype arm i₀ members tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}

open EmitPlane
open Compact.Emit (register)
open Angular.Fan (Profile Window data)
open Scale (kappa)

theorem product_bound {u y : V} (p : mag u ≤ 2) (q : mag y ≤ 15000) :
    |dot u y| ≤ 30000 := by
  have l : (dot u y)^2 + Spatial.sq (cross u y) = Spatial.sq u * Spatial.sq y := by
    simp only [Spatial.sq,dot,cross];ring
  rw [←mag_sq u,←mag_sq y,←mul_pow] at l
  have h : mag u*mag y ≤ 30000 := (mul_le_mul p q (Realize.mag_nn y)
    (by norm_num)).trans (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith only [h,l,nonneg (cross u y),
    mul_nonneg (Realize.mag_nn u) (Realize.mag_nn y)]

theorem height_bound {A : Axes} (f : Frame n) {y : V} (small : mag y ≤ 15000) :
    |f.height n (dot A.R y) (dot A.D y)| ≤ 40000*f.mass := by
  apply f.height_bound le_rfl (by norm_num)
  intro i
  have d := abs_le.mp (product_bound A.depth small)
  have r := abs_le.mp (product_bound A.radial small)
  have p : 0 ≤ f.slope i := by linarith only [f.inc i]
  have l := mul_le_mul_of_nonneg_right (show -31000 ≤ dot A.R y - f.start i by
    linarith only [r,f.band i]) p
  have u := mul_le_mul_of_nonneg_right (show dot A.R y - f.start i ≤ 31000 by
    linarith only [r,f.band i]) p
  rw [f.line,abs_le]
  constructor <;> linarith only [d,l,u,f.inc i]

namespace Sample
variable (x : Sample)

def ptAt (k : Nat) := x.specimen.node k

theorem incident (k : Fin 30) {i} (h : i ∈ corners (core (Logic.N (register x.input)) k)) :
    dot (real (x.seed.planes.normal i)) (x.ptAt k.val) = (x.seed.planes.offset i:ℝ) := by
  have c : x.ptAt k.val = real (x.seed.planes.raw.locate (core _ k)) := by
    unfold ptAt Realize.Data.node
    simp only [Nat.mod_eq_of_lt k.isLt]
    rfl
  rw [c,←Raw.cast_dot]
  exact congrArg (fun z : ℚ => (z:ℝ)) (x.valid.signs.tight _ (core_mem _ k) _ h)

theorem equation27 :
    dot x.axes.S (x.ptAt 27) = 0 ∧
    dot (x.axes.D + (x.seed.taper:ℝ) • x.axes.R) (x.ptAt 27) = 750*(x.seed.taper:ℝ) ∧
    dot ((-2,0,15):V) (x.ptAt 27) = 1/1000 := by
  have h : dot x.axes.S (x.ptAt 27) = 0 := by
    rw [←Rat.cast_zero]
    exact x.incident 27 (i:=Pattern.label .Q) (by simp [core,fixed,corners])
  refine ⟨h,?_,?_⟩
  · have q := x.incident 27 (i:=I) (by simp [core,fixed,corners])
    change dot (real (x.seed.cot • x.seed.S - x.seed.D - x.seed.taper • x.seed.R)) _ =
      ((-750*x.seed.taper:ℚ):ℝ) at q
    simp only [Angular.Fan.transport_sub,Angular.Fan.transport_smul,Rat.cast_mul,
      Rat.cast_neg,Rat.cast_ofNat] at q
    change dot ((x.seed.cot:ℝ) • x.axes.S - x.axes.D - (x.seed.taper:ℝ) • x.axes.R)
      (x.ptAt 27) = _ at q
    rw [dot_swap,dot_minus,dot_minus,dot_right,dot_swap _ x.axes.S,h,dot_right] at q
    rw [dot_swap,dot_plus,dot_right]
    linarith only [q]
  · have q := x.incident 27 (i:=Pattern.label .Z) (by simp [core,fixed,corners])
    norm_num [Seed.planes,Seed.half,Seed.row,real,dot,Pattern.label] at q
    norm_num [dot]
    linarith only [q]

theorem equation28 (small : mag (x.ptAt 28) ≤ 15000) :
    dot x.axes.S (x.ptAt 28) = 0 ∧
    |dot x.axes.R (x.ptAt 28)-830| ≤ 40000*Real.sqrt x.t ∧
    dot ((0,1,0):V) (x.ptAt 28) = 0 := by
  have h : dot x.axes.S (x.ptAt 28) = 0 := by
    rw [←Rat.cast_zero]
    exact x.incident 28 (i:=Pattern.label .Q) (by simp [core,fixed,corners])
  refine ⟨h,?_,?_⟩
  · have e := x.profile.localCert .endPlane (x.ptAt 28)
    have q : gap x.seed.planes W (x.ptAt 28) = 0 :=
      sub_eq_zero.mpr (x.incident 28 (i:=W) (by simp [core,fixed,corners])).symm
    have m := e.transfer.2.1.mp q
    let y := x.ptAt 28
    change x.fan.height (Logic.N (register x.input)) (dot x.axes.R y) (dot x.axes.D y) -
      kappa x.t * (dot x.axes.R y - 830) - dot x.axes.S y = 0 at m
    have b := height_bound (A:=x.axes) x.fan small
    have w : x.fan.height (Logic.N (register x.input)) (dot x.axes.R (x.ptAt 28))
        (dot x.axes.D (x.ptAt 28)) = (dot x.axes.R (x.ptAt 28)-830) * kappa x.t := by
      unfold y at m
      linarith only [h,m]
    have k : 0 < kappa x.t := pow_pos x.profile.scale.pos 3
    rw [w,abs_mul,abs_of_pos k] at b
    apply le_trans _ (mul_le_mul_of_nonneg_left x.bound (by norm_num : (0:ℝ) ≤ 40000))
    rw [←mul_div_assoc,le_div_iff₀ k]
    exact b
  · have q := x.incident 28 (i:=Pattern.H) (by simp [core,fixed,corners])
    norm_num [Seed.planes,Seed.half,EmitPlane.Support.base,real,dot,Pattern.H] at q
    norm_num [dot]
    linarith only [q]

end Sample

end
end Bloom.Plan.MeshCert
