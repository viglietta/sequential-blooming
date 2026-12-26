import Blooming.FlatIntegers
import Blooming.TwoBranch

namespace Bloom.Plan.IntegerHull
open Pattern Target Spatial
variable {n : Nat}
def neg (x : Quad) : Quad := ⟨-x.x,-x.y,-x.z,0⟩

namespace Data
variable (d : Data n)

def liftedRow (i : Fin (n+16)) (strict : Bool) (u p : Quad) (μ : ℤ) :=
  (vertices n).all fun x =>
    if face i.succ ∈ corners x then flatTest strict (d.plane (face i.succ))
      (d.plane (face ((Pattern.tree n).parent i))) u p μ (d.vertex x)
    else true

variable {d} {i : Fin (n+16)} {u p : Quad} {μ : ℤ} {strict : Bool}

theorem row_pass (ok : d.check = true) (pp : 0 < p.w) (test : d.liftedRow i strict u p μ = true)
    {x} (hx : (d.signs ok).body.onFace i.succ x) :
    pass strict (Spatial.dot (v u) ((d.signs ok).body.lift i x - atQ p) -
      (μ:ℝ) * ((d.raw.offset (face ((Pattern.tree n).parent i)):ℝ) -
        Spatial.dot (real (d.raw.parentForm i)) x)) := by
  apply (d.signs ok).lifted _ _ hx
  intro z hz mem
  have e := List.all_eq_true.mp test z hz
  rw [ite_eq_left mem] at e
  have t := flatTest_ok ((d.signs ok).normal_pos _) ((d.signs ok).normal_pos _) (pos ok hz) pp e
  simp only [raw,Function.comp_apply,Rat.cast_intCast]
  exact t

theorem row_positive (ok : d.check = true) (pp : 0 < p.w) (test : d.liftedRow i true u p 0 = true)
    {x} (hx : (d.signs ok).body.onFace i.succ x) :
    0 < Spatial.dot (v u) ((d.signs ok).body.lift i x - atQ p) := by
  simpa only [Int.cast_zero,zero_mul,sub_zero] using (row_pass ok pp test hx).2 rfl

theorem row_separation (ok : d.check = true) (pp : 0 < p.w)
    (test : d.liftedRow i false (neg u) p 1 = true)
    {x} (hx : (d.signs ok).body.onFace i.succ x)
    (h : 0 ≤ Spatial.dot (v u) ((d.signs ok).body.lift i x - atQ p)) :
    (d.signs ok).body.lift i x = x := by
  have e := (row_pass ok pp test hx).1
  have invert (y : V) : Spatial.dot (v (neg u)) y = -Spatial.dot (v u) y := by
    simp [v,neg,normal,real,Spatial.dot]
    ring
  rw [invert,Int.cast_one,one_mul] at e
  apply Solid.fixes _ i x hx.2 _ 1
  refine le_antisymm (hx.1 _) ?_
  let f := face ((Pattern.tree n).parent i)
  change d.raw.level f ≤ Spatial.dot (d.raw.plane f) x
  rw [Raw.level,Raw.plane_dot]
  apply mul_le_mul_of_nonneg_left _ ((d.signs ok).factor_pos _).le
  exact sub_nonpos.mp ((sub_nonneg.mp e).trans (neg_nonpos.mpr h))

def lowerRow (d : Data n) (f : Face n) (u p : Quad) :=
  (vertices n).all fun x =>
    if f ∈ corners x then decide (0 ≤ diff u (d.vertex x) p) else true

theorem lower_pass (ok : d.check = true) (pp : 0 < p.w) {f : Face n}
    (test : d.lowerRow f u p = true) {x} (hx : (d.signs ok).body.onFace (number f) x) :
    0 ≤ Spatial.dot (v u) (x - atQ p) := by
  refine ((d.signs ok).from_corners hx (L:=fun y => Spatial.dot (v u) (y-atQ p))
    ⟨v u,-Spatial.dot (v u) (atQ p),fun _ => dot_minus ..⟩ (strict:=false) ?_).1
  intro y hy mem
  have e := List.all_eq_true.mp test y hy
  rw [ite_eq_left mem,decide_eq_true_eq] at e
  have h : (0:ℝ) ≤ diff u (d.vertex y) p := by exact_mod_cast e
  have xp := pos ok hy
  rw [diff_eq _ xp pp] at h
  exact ⟨(mul_nonneg_iff_of_pos_left (by unfold weight; positivity)).mp h,by simp⟩

end Data
end Bloom.Plan.IntegerHull
