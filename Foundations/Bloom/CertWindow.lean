import Bloom.CertPierce

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

open V

structure Window (R : Type) where
  row : Row R
  old : V R
  axis : V R
  direction : V R
  deriving Repr

def grid : Int := 10^50

def limit (n : Int) := grid * grid * n

def const (n : Int) : Box := ⟨n,n⟩

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem constant_holds (n : Int) : (const n).Holds (n : K) := ⟨le_refl _,le_refl _⟩

namespace Window

variable {R : Type} [Mul R] [Add R] [Sub R]

def offset (w : Window R) := dot w.axis w.old

def radial [Inv R] (w : Window R) := w.offset + dot w.direction (w.row.hit - w.row.p)

def result (w : Window R) :=
  (w.row.u+w.row.v)*w.offset + dot w.direction (w.row.numerator w.row.p)

def check (w : Window Box) (lo hi : Int) : Bool :=
  w.row.check && (w.result - (w.row.u+w.row.v)*const (limit lo)).positive &&
    ((w.row.u+w.row.v)*const (limit hi) - w.result).positive

structure Fits (w : Window Box) (x : Window K) : Prop where
  row : w.row.Fits x.row
  old : Under w.old x.old
  axis : Under w.axis x.axis
  direction : Under w.direction x.direction

theorem sound {w : Window Box} {x : Window K} {lo hi : Int} (h : Fits w x)
    (ok : w.check lo hi = true) :
    x.row.Transverse ∧ (limit lo : K) < x.radial ∧ x.radial < (limit hi : K) := by
  simp only [check, Bool.and_eq_true] at ok
  refine ⟨Row.sound h.row ok.1.1,?_⟩
  obtain ⟨⟨u,v⟩,_⟩ := (show (w.row.u.positive = true ∧ w.row.v.positive = true) ∧ _
    from by simpa only [Row.check, Bool.and_eq_true] using ok.1.1)
  have hu := h.row.left.pos u
  have hv := h.row.right.pos v
  have hs := h.row.left.add h.row.right
  have hr : w.result.Holds x.result :=
    (hs.mul (h.axis.dot h.old)).add (h.direction.dot (h.row.num h.row.P))
  have hl := (hr.sub (hs.mul (constant_holds (limit lo)))).pos ok.1.2
  have hh := ((hs.mul (constant_holds (limit hi))).sub hr).pos ok.2
  have eq : x.result = (x.row.u+x.row.v) * x.radial := by
    unfold result radial
    rw [Row.num_hit x.row hu hv, Semiring.left_distrib]
  rw [eq] at hl hh
  exact ⟨(mul_lt_mul_iff_of_pos_left (center_pos hu hv)).mp (OrderedAdd.sub_pos_iff.mp hl),
    (mul_lt_mul_iff_of_pos_left (center_pos hu hv)).mp (OrderedAdd.sub_pos_iff.mp hh)⟩

end Window
end Bloom.Cert
