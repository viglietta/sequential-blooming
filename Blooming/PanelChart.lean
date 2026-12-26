import Blooming.RawSolidSwing
import Blooming.Separation

namespace Bloom.Spatial
noncomputable section

structure Chart where
  r : V
  d : V
  unitR : sq r = 1
  unitD : sq d = 1
  right : dot r d = 0

namespace Chart
variable (c : Chart)
def s := cross c.r c.d
def read (p : V) : V := (dot c.r p,dot c.d p,dot c.s p)
def world (p : V) : V := p.1 • c.r + p.2.1 • c.d + p.2.2 • c.s

theorem unitS : sq c.s = 1 := by simp [s,swing_cross,c.unitR,c.unitD,c.right]
theorem rs : dot c.r c.s = 0 := dot_perp ..
theorem ds : dot c.d c.s = 0 := (dot_swap ..).trans (orthogonal ..)
theorem sd : cross c.s c.r = c.d := by
  rw [s,double_cross,dot_swap c.d,c.right,show dot c.r c.r = 1 from c.unitR,one_smul,
    zero_smul,sub_zero]

theorem dr : cross c.d c.s = c.r := by
  have e : cross c.d c.s = -cross c.s c.d := by ext <;> simp [cross] <;> ring
  rw [e,s,double_cross,c.right,show dot c.d c.d = 1 from c.unitD,one_smul,zero_smul,
    zero_sub,neg_neg]

theorem minus (x y : V) : c.read (x-y) = c.read x - c.read y := by simp [read,dot_minus]
theorem plus (x y : V) : c.read (x+y) = c.read x + c.read y := by simp [read,dot_plus]
theorem times (x : V) (t : ℝ) : c.read (t • x) = t • c.read x := by simp [read,dot_right]

theorem inject : Function.Injective c.read := by
  intro x y h
  have a : c.read (x-y) = 0 := by rw [minus,h,sub_self]
  simp only [read,Prod.mk_eq_zero] at a
  have e : cross c.s (x-y) = 0 := by rw [s,double_cross,a.1,a.2.1,zero_smul,zero_smul,sub_zero]
  have v := swing_cross c.s (x-y)
  rw [e,c.unitS,a.2.2] at v
  apply sub_eq_zero.mp
  apply sq_zero
  simpa [show sq 0 = 0 by simp [sq,dot]] using v.symm

theorem local_world (p : V) : c.read (c.world p) = p := by
  have rr : dot c.r c.r = 1 := c.unitR
  have dd : dot c.d c.d = 1 := c.unitD
  have ss : dot c.s c.s = 1 := c.unitS
  simp [read,world,dot_plus,dot_right,rr,dd,ss,c.right,c.rs,c.ds,
    (dot_swap c.s c.r).trans c.rs,(dot_swap c.d c.r).trans c.right,(dot_swap c.s c.d).trans c.ds]

theorem world_local (p : V) : c.world (c.read p) = p := c.inject (c.local_world _)

theorem scalar (x y : V) : dot (c.read x) (c.read y) = dot x y := by
  conv => rhs; lhs; rw [← c.world_local x]
  simp only [world,read]
  rw [dot_swap (_ + _) y,dot_plus,dot_plus,dot_right,dot_right,dot_right,
    dot_swap y c.r,dot_swap y c.d,dot_swap y c.s]
  rfl

theorem lagrange (a b x y : V) :
    dot (cross a b) (cross x y) = dot a x * dot b y - dot b x * dot a y := by
  simp [dot,cross]
  ring

theorem vector_product (x y : V) : c.read (cross x y) = cross (c.read x) (c.read y) := by
  have a := lagrange c.d c.s x y
  have b := lagrange c.s c.r x y
  have d := lagrange c.r c.d x y
  rw [c.dr] at a
  rw [c.sd] at b
  exact Prod.ext a (Prod.ext b d)

theorem vector_map (x y : V) :
    c.read (vector x y) = vector (c.read x) (c.read y) := by
  rw [vector,vector,c.times,c.vector_product,c.scalar]

theorem turn_map (w : V) (t : ℝ) (x : V) :
    c.read (turn w t x) = turn (c.read w) t (c.read x) := by
  apply unique _ (cayley ..)
  rw [Equation,← minus,cayley,times,vector_product,plus]

theorem reverse_turn (u v x : V) (t : ℝ) :
    turn (vector u v) t (turn (vector v u) t x) = x := by
  apply unique (cayley ..)
  have neg : vector u v = -vector v u := by
    rw [vector,vector,dot_swap,show cross u v = -cross v u by ext <;> simp [cross] <;> ring,smul_neg]
  have e (a b : V) : cross (-a) b = -cross a b := by ext <;> simp [cross] <;> ring
  rw [Equation,neg,e,smul_neg,← neg_sub (turn _ _ _) x,cayley,add_comm x]
end Chart
end
end Bloom.Spatial
