import Blooming.AngularSmallSenseRims
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit

open Plan.MeshCert (Sample)
namespace Local
variable (X : Sample)
abbrev dim := size X.input + 16
abbrev body := X.specimen.body
abbrev A := number (n:=size X.input) (label .a)
abbrev B := number (n:=size X.input) (label .B)
abbrev W := wall X.input
abbrev pos := X.ptAt
abbrev R := X.axes.R
abbrev D := X.axes.D
abbrev r (j : ℕ) := dot (R X) (pos X j)
abbrev d (j : ℕ) := dot (D X) (pos X j)

theorem vertex (k : Fin 30) {f : Face (size X.input)}
    (j : f ∈ corners (core (size X.input) k)) : (body X).onFace (number f) (pos X k.val) := by
  have w := (X.valid.table.shape.faces _ (core_mem _ k) f).mpr j
  unfold pos Sample.ptAt Realize.Data.node
  simp only [Nat.mod_eq_of_lt k.isLt]
  exact w

theorem W6 : (body X).onFace (W X) (pos X 6) :=
  vertex X 6 (f:=Pattern.W) (List.mem_cons_of_mem _ List.mem_cons_self)
theorem W4 : (body X).onFace (W X) (pos X 4) :=
  vertex X 4 (f:=Pattern.W) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
theorem W28 : (body X).onFace (W X) (pos X 28) :=
  vertex X 28 (f:=Pattern.W) (List.mem_cons_of_mem _ List.mem_cons_self)
theorem a0 : (body X).onFace (A X) (pos X 0) :=
  vertex X 0 (f:=label .a) (List.mem_cons_of_mem _ List.mem_cons_self)
theorem a22 : (body X).onFace (A X) (pos X 22) :=
  vertex X 22 (f:=label .a) (List.mem_cons_of_mem _ List.mem_cons_self)
theorem a23 : (body X).onFace (A X) (pos X 23) :=
  vertex X 23 (f:=label .a) (List.mem_cons_of_mem _ List.mem_cons_self)
theorem B0 : (body X).onFace (B X) (pos X 0) :=
  vertex X 0 (f:=label .B) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
theorem B1 : (body X).onFace (B X) (pos X 1) :=
  vertex X 1 (f:=label .B) (List.mem_cons_of_mem _ List.mem_cons_self)
theorem B18 : (body X).onFace (B X) (pos X 18) :=
  vertex X 18 (f:=label .B) (List.mem_cons_of_mem _ List.mem_cons_self)

theorem WA : A X ≠ W X := fun k => by
  have q := congrArg (face (n:=size X.input)) k
  change face (n:=size X.input) (number (label .a)) = face (n:=size X.input) (number Pattern.W) at q
  rw [face_number,face_number] at q
  simp [Pattern.W,label] at q
theorem BW : W X ≠ B X := fun k => by
  have q := congrArg (face (n:=size X.input)) k
  change face (n:=size X.input) (number Pattern.W) = face (n:=size X.input) (number (label .B)) at q
  rw [face_number,face_number] at q
  simp [Pattern.W,label] at q

structure Box : Prop where
  origin : 900 ≤ r X 6 ∧ r X 6 ≤ 904
  line : |d X 6| ≤ 1
  tip : 2587 ≤ r X 4 ∧ r X 4 ≤ 2593
  high : 301 ≤ d X 4 ∧ d X 4 ≤ 306
  root : 828 ≤ r X 28 ∧ r X 28 ≤ 832
  width : 94 ≤ d X 28 ∧ d X 28 ≤ 100

def ratio := (d X 4 - d X 6)/(r X 4 - r X 6)
def side := D X - ratio X • R X

theorem sideAt (x : V) : dot (side X) (x - pos X 6) =
    dot (D X) x - d X 6 - ratio X * (dot (R X) x - r X 6) := by
  unfold side d r
  rw [dot_swap,dot_minus,dot_right,dot_swap,dot_swap _ (R X),dot_minus,dot_minus]

end Local
end
end Bloom.Angular.Sense
