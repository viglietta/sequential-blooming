import Bloom.CertVector

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

open V

structure Row (R : Type) where
  x : V R
  y : V R
  p : V R
  q : V R
  r : V R
  tail : List (V R)
  deriving Repr

namespace Row

variable {R : Type}

def edges (s : Row R) :=
  (s.p :: s.q :: s.r :: s.tail).zip (s.q :: s.r :: s.tail ++ [s.p])

variable [Sub R] [Mul R] [Add R]

def N (s : Row R) := cross (s.q - s.p) (s.r - s.p)
def u (s : Row R) := dot s.N (s.p-s.y)
def v (s : Row R) := dot s.N (s.x-s.p)
def numerator (s : Row R) (a : V R) := scale s.u (s.x-a) + scale s.v (s.y-a)
def inside (s : Row R) (a b : V R) := dot (cross s.N (b-a)) (s.numerator a)
def hit [Inv R] (s : Row R) := center s.u s.v s.x s.y

def check (s : Row Box) : Bool :=
  s.u.positive && s.v.positive && s.edges.all fun e => (s.inside e.1 e.2).positive

def Transverse (s : Row K) : Prop :=
  0 < dot s.N (s.x-s.p) ∧ dot s.N (s.y-s.p) < 0 ∧
  (∃ t : K, 0 < t ∧ t < 1 ∧ s.hit = s.x + scale t (s.y-s.x)) ∧
  dot s.N (s.hit-s.p) = 0 ∧
  ∀ e ∈ s.edges, 0 < dot (cross s.N (e.2-e.1)) (s.hit-e.1)

structure Fits (a : Row Box) (x : Row K) : Prop where
  X : Under a.x x.x
  Y : Under a.y x.y
  P : Under a.p x.p
  Q : Under a.q x.q
  R0 : Under a.r x.r
  sides : ∀ e ∈ x.edges, ∃ d ∈ a.edges, Under d.1 e.1 ∧ Under d.2 e.2

variable {a : Row Box} {x : Row K}

theorem Fits.normal (h : Fits a x) : Under a.N x.N := (h.Q.sub h.P).cross (h.R0.sub h.P)
theorem Fits.left (h : Fits a x) : a.u.Holds x.u := h.normal.dot (h.P.sub h.Y)
theorem Fits.right (h : Fits a x) : a.v.Holds x.v := h.normal.dot (h.X.sub h.P)
theorem Fits.num (h : Fits a x) {b : V Box} {y : V K} (hb : Under b y) :
    Under (a.numerator b) (x.numerator y) :=
  ((h.X.sub hb).scale h.left).add ((h.Y.sub hb).scale h.right)

theorem num_hit (s : Row K) (hu : 0 < s.u) (hv : 0 < s.v) (n a : V K) :
    dot n (s.numerator a) = (s.u+s.v) * dot n (s.hit-a) := by
  unfold hit
  rw [dot_center hu hv]
  simp only [numerator, dot, scale, add_eq, sub_eq]
  grind

theorem hit_plane (s : Row K) (hu : 0 < s.u) (hv : 0 < s.v) :
    dot s.N (s.hit - s.p) = 0 := by
  have eq : dot s.N (s.y-s.p) = -s.u := by
    simp only [u, dot, sub_eq]
    grind
  have h := dot_center hu hv s.x s.y s.N s.p
  rw [eq] at h
  change (s.u+s.v) * dot s.N (s.hit - s.p) = s.u*s.v + s.v*(-s.u) at h
  have h' : (s.u+s.v)⁻¹ * (s.u+s.v) = 1 := Field.inv_mul_cancel (by grind)
  grind

theorem sound (h : Fits a x) (ok : a.check = true) : x.Transverse := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at ok
  have hu := h.left.pos ok.1.1
  have hv := h.right.pos ok.1.2
  refine ⟨hv,?_,center_seg hu hv _ _,hit_plane _ hu hv,?_⟩
  · have eq : dot x.N (x.y-x.p) = -x.u := by
      simp only [u,dot,sub_eq]
      grind
    rw [eq]
    grind
  · intro e he
    obtain ⟨d,hd,h1,h2⟩ := h.sides e he
    have positive := ((h.normal.cross (h2.sub h1)).dot (h.num h1)).pos (ok.2 d hd)
    rw [num_hit x hu hv] at positive
    apply (mul_lt_mul_iff_of_pos_left (center_pos hu hv)).mp
    rw [Semiring.mul_zero]
    exact positive

end Row
end Bloom.Cert
