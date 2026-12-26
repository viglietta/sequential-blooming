import Bloom.CertProof
import Bloom.TraceOrder

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref

open Trace

def flag : Face → Option Flag
  | .A => some .A
  | .a => some .a
  | .B => some .B
  | .b => some .b
  | .C => some .C
  | .D => some .D
  | .d => some .d
  | .E => some .E
  | .G => some .G
  | .P => some .P
  | .Z => some .Z
  | .T => some .T
  | .H | .c => none

def Test.applies (σ : Settings) (h : Flag) (r : Test) : Bool :=
  flag r.moving == some h && r.others.all fun f =>
    match flag f with
    | some i => σ i == decide (f ∈ r.flat)
    | none => false

def flags : List Flag :=
  [.A,.a,.B,.b,.C,.D,.d,.E,.G,.P,.Z,.T,.R,.V,.Q,.guard]

def small (A a B b C D d E G P : Bool) : Settings
  | .A => A
  | .a => a
  | .B => B
  | .b => b
  | .C => C
  | .D => D
  | .d => d
  | .E => E
  | .G => G
  | .P => P
  | _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def agrees (σ : Settings) (i : Flag) := blocked σ i == tests.any (Test.applies σ i)

theorem checked : ∀ A a B b C D d E G P : Bool,
    flags.all (agrees (small A a B b C D d E G P)) = true := by decide +kernel

theorem table (σ : Settings) (i : Flag) :
    blocked σ i = tests.any (Test.applies σ i) := by
  have hm : i ∈ flags := by cases i <;> decide
  have eq := List.all_eq_true.mp
    (checked (σ .A) (σ .a) (σ .B) (σ .b) (σ .C) (σ .D) (σ .d) (σ .E) (σ .G) (σ .P)) i hm
  unfold agrees at eq
  have h := eq_of_beq eq
  cases i <;> exact h

theorem blocked_iff (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    (σ : Settings) (i : Flag) :
    blocked σ i = true ↔ ∃ r ∈ tests, r.applies σ i = true ∧ r.wellFormed = true ∧
      (Expr.row sqrt vals r.pose).Transverse := by
  rw [table,List.any_eq_true]
  constructor
  · rintro ⟨r,hr,hr'⟩
    exact ⟨r,hr,hr',order sqrt params r hr⟩
  · rintro ⟨r,hr,hr',_⟩
    exact ⟨r,hr,hr'⟩

end Ref
end Bloom.Cert
