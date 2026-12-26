import Blooming.RawSolidData

namespace Bloom.Plan.IntegerHull
open Pattern Target
structure Quad where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  deriving Inhabited

def normal (a : Quad) : PointQ := (a.x,a.y,a.z)
def point (p : Quad) : PointQ := ((p.x:ℚ)/p.w,(p.y:ℚ)/p.w,(p.z:ℚ)/p.w)
def lhs (a p : Quad) := a.x*p.x+a.y*p.y+a.z*p.z
def rhs (a p : Quad) := a.w*p.w

theorem dot (a p : Quad) : Raw.qdot (normal a) (point p) = (lhs a p:ℚ) / p.w := by
  simp only [Raw.qdot,normal,point,lhs,Int.cast_add,Int.cast_mul]
  ring

theorem eq {a p : Quad} (h : 0 < p.w) (e : lhs a p = rhs a p) :
    Raw.qdot (normal a) (point p) = (a.w:ℚ) := by
  rw [dot,div_eq_iff (by exact_mod_cast h.ne')]
  unfold rhs at e
  exact_mod_cast e

theorem lt {a p : Quad} (h : 0 < p.w) (e : lhs a p < rhs a p) :
    Raw.qdot (normal a) (point p) < (a.w:ℚ) := by
  rw [dot,div_lt_iff₀ (by exact_mod_cast h)]
  unfold rhs at e
  exact_mod_cast e

variable {n : Nat}

structure Data (n : Nat) where
  plane : Face n → Quad
  vertex : Triple n → Quad

namespace Data
variable (d : Data n)
def raw : Raw n := ⟨normal ∘ d.plane,fun f => (d.plane f).w,point ∘ d.vertex⟩

def row (x : Triple n) : Bool :=
  let p := d.vertex x
  decide (0 < p.w) && (faces n).all fun f =>
    let a := d.plane f
    if f ∈ corners x then decide (lhs a p = rhs a p)
    else decide (lhs a p < rhs a p)

def check : Bool := decide (0 < n) && (vertices n).all d.row

theorem signs (ok : d.check = true) : d.raw.Signs := by
  simp only [check,row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1,?_,?_⟩
  · intro x hx f hf
    apply eq (ok.2 x hx).1
    simpa only [ite_eq_left hf,decide_eq_true_eq] using
      (ok.2 x hx).2 f ((face_count n).2.2 f)
  intro x hx f hf
  apply lt (ok.2 x hx).1
  simpa only [ite_eq_right hf,decide_eq_true_eq] using
    (ok.2 x hx).2 f ((face_count n).2.2 f)

end Data
end Bloom.Plan.IntegerHull
