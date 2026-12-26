import Blooming.AngularSmallSeed

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

structure Window (b : Seed n) : Prop where
  u : (636:ℝ)/1000 ≤ b.u ∧ (b.u:ℝ) ≤ 637/1000
  r : (108:ℝ)/100000 ≤ b.rScale ∧ (b.rScale:ℝ) ≤ 110/100000
  d : (390:ℝ)/10^11 ≤ b.dScale ∧ (b.dScale:ℝ) ≤ 393/10^11
  s : (358:ℝ)/10^8 ≤ b.sScale ∧ (b.sScale:ℝ) ≤ 361/10^8

def baseSq (u : ℝ) := 6284099556 - 77446568880*u + 297735555600*u^2

theorem base_form (b : Seed n) :
    Spatial.sq (real b.R) = (b.rScale:ℝ)^2 * 842805 ∧
    Spatial.sq (real b.D) = (b.dScale:ℝ)^2 * (842805 * baseSq b.u) ∧
    Spatial.sq (real b.S) = (b.sScale:ℝ)^2 * baseSq b.u ∧
    -dot (real b.D) wall = (b.dScale:ℝ) * (983047752000 * b.u) ∧
    -dot (real b.S) wall = (b.sScale:ℝ) * (2151293580*b.u-349116642) ∧
    dot (real b.R) (cross (real b.D) (real b.S)) =
      (b.rScale:ℝ)*b.dScale*b.sScale*(842805 * baseSq b.u) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp [Seed.R,Seed.D,Seed.S,Seed.S₀,wall,EmitPlane.Support.fixedC,EmitPlane.Support.fixedE,
      real,Spatial.sq,dot,cross,Planes.wedge,baseSq] <;> ring

theorem Window.base (w : Window b) :
    77300000000 ≤ baseSq b.u ∧ baseSq b.u ≤ 77900000000 := by
  have x := pow_le_pow_left₀ (by norm_num) w.u.1 2
  have y := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 636/1000).trans w.u.1) w.u.2 2
  unfold baseSq
  constructor <;> linarith only [x,y,w.u]

theorem between {x y a b c d : ℝ} (p : 0 ≤ a) (q : 0 ≤ c)
    (u : a ≤ x ∧ x ≤ b) (v : c ≤ y ∧ y ≤ d) : a*c ≤ x*y ∧ x*y ≤ b*d := by
  exact ⟨mul_le_mul u.1 v.1 q (p.trans u.1),
    mul_le_mul u.2 v.2 (q.trans v.1) (p.trans (u.1.trans u.2))⟩

theorem squared {x a b : ℝ} (p : 0 ≤ a) (u : a ≤ x ∧ x ≤ b) :
    a^2 ≤ x^2 ∧ x^2 ≤ b^2 :=
  ⟨pow_le_pow_left₀ p u.1 _,pow_le_pow_left₀ (p.trans u.1) u.2 _⟩

theorem Window.lengths (w : Window b) :
    (9/10 ≤ Spatial.sq (real b.R) ∧ Spatial.sq (real b.R) ≤ 11/10) ∧
    (98/100 ≤ Spatial.sq (real b.D) ∧ Spatial.sq (real b.D) ≤ 102/100) ∧
    (98/100 ≤ Spatial.sq (real b.S) ∧ Spatial.sq (real b.S) ≤ 102/100) := by
  obtain ⟨x,y,z,_⟩ := base_form b
  rw [x,y,z]
  have h : 842805 * 77300000000 ≤ (842805:ℝ) * baseSq b.u ∧
      (842805:ℝ) * baseSq b.u ≤ 842805 * 77900000000 := by
    constructor <;> linarith only [w.base]
  have m := between (by norm_num) (by norm_num) (squared (by norm_num) w.d) h
  have k := between (by norm_num) (by norm_num) (squared (by norm_num) w.s) w.base
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [m,k,squared (by norm_num) w.r]

end
end Bloom.Angular.Fan
