import Bloom.CertBox

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

structure V (R : Type) where
  x : R
  y : R
  z : R
  deriving Repr

namespace V

variable {R : Type}

instance [Sub R] : Sub (V R) := ⟨fun p q => ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩⟩
instance [Add R] : Add (V R) := ⟨fun p q => ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩⟩

def scale [Mul R] (a : R) (p : V R) : V R := ⟨a*p.x,a*p.y,a*p.z⟩

def dot [Mul R] [Add R] (p q : V R) : R := p.x*q.x + p.y*q.y + p.z*q.z

def cross [Mul R] [Sub R] (p q : V R) : V R :=
  ⟨p.y*q.z-p.z*q.y, p.z*q.x-p.x*q.z, p.x*q.y-p.y*q.x⟩

def Under (a : V Box) (x : V K) : Prop :=
  a.x.Holds x.x ∧ a.y.Holds x.y ∧ a.z.Holds x.z

variable {a b : V Box} {x y : V K}

theorem Under.add (ha : Under a x) (hb : Under b y) : Under (a+b) (x+y) :=
  ⟨ha.1.add hb.1,ha.2.1.add hb.2.1,ha.2.2.add hb.2.2⟩

theorem Under.sub (ha : Under a x) (hb : Under b y) : Under (a-b) (x-y) :=
  ⟨ha.1.sub hb.1,ha.2.1.sub hb.2.1,ha.2.2.sub hb.2.2⟩

theorem Under.scale {c : Box} {z : K} (ha : Under a x) (hc : c.Holds z) :
    Under (scale c a) (scale z x) :=
  ⟨hc.mul ha.1,hc.mul ha.2.1,hc.mul ha.2.2⟩

theorem Under.dot (ha : Under a x) (hb : Under b y) : Box.Holds (dot a b) (dot x y) :=
  ((ha.1.mul hb.1).add (ha.2.1.mul hb.2.1)).add (ha.2.2.mul hb.2.2)

theorem Under.cross (ha : Under a x) (hb : Under b y) : Under (cross a b) (cross x y) :=
  ⟨(ha.2.1.mul hb.2.2).sub (ha.2.2.mul hb.2.1),
    (ha.2.2.mul hb.1).sub (ha.1.mul hb.2.2), (ha.1.mul hb.2.1).sub (ha.2.1.mul hb.1)⟩

theorem add_eq [Add R] (p q : V R) : p+q = ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩ := rfl
theorem sub_eq [Sub R] (p q : V R) : p-q = ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩ := rfl

def center [Add R] [Mul R] [Inv R] (u v : R) (x y : V R) :=
  scale (u+v)⁻¹ (scale u x + scale v y)

theorem center_pos {u v : K} (hu : 0 < u) (hv : 0 < v) : 0 < u+v := by grind

theorem center_seg {u v : K} (hu : 0 < u) (hv : 0 < v) (x y : V K) :
    ∃ t : K, 0 < t ∧ t < 1 ∧ center u v x y = x + scale t (y-x) := by
  have h := center_pos hu hv
  have he : (u+v)⁻¹ * (u+v) = 1 := Field.inv_mul_cancel (by grind)
  refine ⟨v * (u+v)⁻¹,mul_pos hv (inv_pos_iff.mpr h),?_,?_⟩
  · apply (mul_inv_lt_iff_lt_mul _ _ h).mpr
    grind
  · simp only [center, scale, add_eq, sub_eq, V.mk.injEq]
    grind

theorem dot_center {u v : K} (hu : 0 < u) (hv : 0 < v) (x y n a : V K) :
    (u+v) * dot n (center u v x y - a) = u * dot n (x-a) + v * dot n (y-a) := by
  have h := center_pos hu hv
  have he : (u+v)⁻¹ * (u+v) = 1 := Field.inv_mul_cancel (by grind)
  simp only [center, scale, dot, add_eq, sub_eq]
  grind

end V
end Bloom.Cert
