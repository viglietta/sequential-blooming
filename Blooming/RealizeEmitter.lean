import Blooming.RealizePacked

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

open Cert.Ref.Panel (U)

def cotan (t : ℝ) := (1-t^2)/(2*t)
def csc (t : ℝ) := (1+t^2)/(2*t)

theorem cotan_form {e n : V} (u : Spatial.sq e = 1) (z : dot n e = 0)
    {t : ℝ} (p : 0 < t) :
    cotan t • n - cross n e = csc t • turn e t n := by
  have k : cross e (cross e n) = -n := by
    rw [cross_twice,dot_swap e n,z,zero_smul,show dot e e = 1 from u,one_smul,zero_sub]
  rw [anti n e,sub_neg_eq_add,turn,denom,u,mul_one,k]
  have a : 0 < 1+t^2 := by positivity
  have h : cotan t = csc t - csc t * (2*t^2/(1+t^2)) := by
    unfold cotan csc
    field_simp
    ring
  have g : csc t * (2*t/(1+t^2)) = 1 := by
    unfold csc
    field_simp
  rw [h,smul_add,smul_add,smul_smul,smul_smul,g,one_smul,smul_neg,sub_smul]
  abel

theorem interface (box : Cert.Brackets bounds v) :
    cotan (smallTurn v) • U v .c - cross (U v .c) (arm v) =
      csc (smallTurn v) • middle v :=
  cotan_form (Panel.unitE v) (Panel.perpendicular v) (bounds24 box).1

theorem interface_limit (box : Cert.Brackets bounds v)
    {S D R : α → V} {t k : α → ℝ}
    (s : Tendsto S ℱ (𝓝 (U v .c))) (d : Tendsto D ℱ (𝓝 (cross (U v .c) (arm v))))
    (e : Tendsto R ℱ (𝓝 (arm v))) (h : Tendsto t ℱ (𝓝 (cotan (smallTurn v))))
    (l : Tendsto k ℱ (𝓝 0)) :
    Tendsto (fun i => dir (t i • S i - D i - k i • R i)) ℱ (𝓝 (middle v)) := by
  have a := ((h.smul s).sub d).sub (l.smul e)
  rw [zero_smul,sub_zero,interface box] at a
  have q : 0 < csc (smallTurn v) := by
    have := (bounds24 box).1
    unfold csc
    positivity
  have nz : middle v ≠ 0 := by
    intro w
    have g := middle_one box
    simp [w,Spatial.sq,dot] at g
  have r := tend_dir a (smul_ne_zero q.ne' nz)
  rw [dir_scale q,unit_dir (middle_one box)] at r
  exact r

theorem Strips.raw_uniform {s t k : α → ℝ} {S D R : α → V}
    (strip : Strips ℱ F s S) (box : Cert.Brackets bounds v) (sc : Tendsto s ℱ (𝓝 0))
    (h : Legacy ℱ F v)
    (ends : ∀ j ∈ [26,27,28,29], Tendsto (fun i => (F i).node j) ℱ (𝓝 (atCorner v j)))
    (split : ∀ᶠ i in ℱ, (F i).plane (some .V) = dir (t i • S i - D i - k i • R i))
    (base : Tendsto S ℱ (𝓝 (U v .c))) (d : Tendsto D ℱ (𝓝 (cross (U v .c) (arm v))))
    (e : Tendsto R ℱ (𝓝 (arm v))) (c : Tendsto t ℱ (𝓝 (cotan (smallTurn v))))
    (l : Tendsto k ℱ (𝓝 0)) : ∀ᶠ i in ℱ, Uniform (F i) :=
  strip.uniform box sc h ends ((interface_limit box base d e c l).congr' (split.mono fun _ y => y.symm)) base

def halfx (s n : V) (b : ℝ) :=
  let t := mag (vector s n)
  (t-b)/(1+t*b)

theorem halfx_limit (box : Cert.Brackets bounds v) {S C : α → V} {b : α → ℝ}
    (s : Tendsto S ℱ (𝓝 (U v .c))) (c : Tendsto C ℱ (𝓝 (U v .C)))
    (l : Tendsto b ℱ (𝓝 (betaTurn v))) :
    Tendsto (fun i => halfx (S i) (C i) (b i)) ℱ (𝓝 (smallTurn v)) := by
  have u := tend_vector s c (Panel.face_sign box).2.1.ne'
  have p : Tendsto (fun i => mag (vector (S i) (C i))) ℱ (𝓝 (fullTurn v)) := by
    have g : fullTurn v = mag (vector (U v .c) (U v .C)) := by
      change mag (W v .c) = _
      rw [Panel.w_pt];rfl
    rw [g]
    exact (tend_dot u u).sqrt
  have a : 0 < fullTurn v := Panel.Kpos box
  have d : 0 < betaTurn v := (Panel.face_sign box).2.2.2.2
  have e : smallTurn v = (fullTurn v-betaTurn v)/(1+fullTurn v*betaTurn v) :=
    Panel.stop_value box
  rw [e]
  exact (p.sub l).div (tendsto_const_nhds.add (p.mul l)) (by positivity)

theorem Strips.rounded (box : Cert.Brackets bounds v)
    {s b e₁ e₂ : α → ℝ} {S C D R : α → V}
    (strip : Strips ℱ F s S) (sc : Tendsto s ℱ (𝓝 0))
    (h : Legacy ℱ F v)
    (ends : ∀ j ∈ [26,27,28,29], Tendsto (fun i => (F i).node j) ℱ (𝓝 (atCorner v j)))
    (base : Tendsto S ℱ (𝓝 (U v .c))) (d : Tendsto D ℱ (𝓝 (cross (U v .c) (arm v))))
    (e : Tendsto R ℱ (𝓝 (arm v))) (parent : Tendsto C ℱ (𝓝 (U v .C)))
    (angle : Tendsto b ℱ (𝓝 (betaTurn v))) (g₁ : Tendsto e₁ ℱ (𝓝 0)) (g₂ : Tendsto e₂ ℱ (𝓝 0))
    (split : ∀ᶠ i in ℱ, let x := halfx (S i) (C i) (b i)
      (F i).plane (some .V) = dir ((cotan x + e₁ i) • S i - D i -
        (s i ^ 6 * (csc x + e₂ i)) • R i)) : ∀ᶠ i in ℱ, Uniform (F i) := by
  have l := halfx_limit box base parent angle
  have h₁ : Tendsto (fun _ : α => (1:ℝ)) ℱ (𝓝 1) := tendsto_const_nhds
  have g : 2 * smallTurn v ≠ 0 := (mul_pos (by norm_num : (0:ℝ)<2) (bounds24 box).1).ne'
  have c := (((h₁.sub (l.pow 2)).div (l.const_mul 2) g).add g₁)
  have k := (sc.pow 6).mul (((h₁.add (l.pow 2)).div (l.const_mul 2) g).add g₂)
  rw [add_zero] at c
  rw [zero_pow (by decide : 6 ≠ 0),zero_mul] at k
  exact strip.raw_uniform box sc h ends split base d e c k

end
end Bloom.Realize
