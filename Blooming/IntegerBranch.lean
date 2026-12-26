import Blooming.BranchFace
import Blooming.IntegerOpening

namespace Bloom.Plan.IntegerHull
open Pattern Target Spatial Branch
variable {n : Nat}

def cp (a b : Quad) : Quad :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x,0⟩
def mix (k : ℤ) (a b : Quad) : Quad :=
  ⟨k*a.x+b.x,k*a.y+b.y,k*a.z+b.z,0⟩

theorem cp_cast (a b : Quad) : real (normal (cp a b)) = cross (real (normal a)) (real (normal b)) := by
  simp [cp,normal,real,cross]

theorem mix_cast (k : ℤ) (a b : Quad) :
    real (normal (mix k a b)) = (k:ℝ) • real (normal a) + real (normal b) := by
  simp [mix,normal,real]

def ahead (p x v : Quad) := decide (lhs v p * x.w < lhs v x * p.w)

theorem ahead_pos {x p v : Quad} (xp : 0 < x.w) (pp : 0 < p.w) (e : ahead p x v = true) :
    0 < Spatial.dot (real (normal v)) (real (point x) - real (point p)) := by
  rw [Solid.dot_diff,sub_pos,← Raw.cast_dot,← Raw.cast_dot,dot,dot]
  have a : (lhs v p:ℚ) / p.w < (lhs v x:ℚ) / x.w := by
    rw [div_lt_div_iff₀ (by exact_mod_cast pp) (by exact_mod_cast xp)]
    exact_mod_cast of_decide_eq_true e
  exact_mod_cast a

namespace Data
variable (d : Data n) (i : Fin (n+16))

def firstCheck : Bool :=
  let a := d.plane (face i.succ)
  let b := d.plane (face ((Pattern.tree n).parent i))
  let u := cp a b
  let p := d.vertex (Raw.endpoint i)
  decide (0 < lhs a b) && (faces n).all fun f =>
    if Raw.Signs.Proper i f then
      let l := cp (d.plane f) u
      let k := mix (2*lhs a b) l (cp l u)
      (vertices n).all fun x =>
        if f ∈ corners x then ahead p (d.vertex x) l && ahead p (d.vertex x) k else true
    else true

theorem internal (ok : d.check = true) (test : d.firstCheck i = true) :
    (d.signs ok).body.motion.Strict (folded _) i := by
  have prod (a b : Quad) : Spatial.dot (real (normal a)) (real (normal b)) = (lhs a b:ℝ) := by
    rw [← Raw.cast_dot,qq]
    simp
  simp only [firstCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at test
  apply (d.signs ok).branch
  · rw [show d.raw.childForm i = normal (d.plane (face i.succ)) from rfl,
      show d.raw.parentForm i = normal (d.plane (face ((Pattern.tree n).parent i))) from rfl, prod]
    exact_mod_cast test.1
  intro f active x hx mem
  have h := test.2 f ((face_count n).2.2 _)
  rw [ite_eq_left active,List.all_eq_true] at h
  specialize h x hx
  rw [ite_eq_left mem,Bool.and_eq_true] at h
  have pp := pos ok (Raw.endpoint_spec (d.signs ok).positive i).1
  have l := ahead_pos (pos ok hx) pp h.1
  have k := ahead_pos (pos ok hx) pp h.2
  simp only [mix_cast,cp_cast,Int.cast_mul,Int.cast_ofNat,← prod] at l k
  exact ⟨l,k⟩

end Data
end Bloom.Plan.IntegerHull
