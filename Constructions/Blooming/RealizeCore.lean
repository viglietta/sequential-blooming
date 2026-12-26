import Blooming.RealizeShift

namespace Bloom.Realize
noncomputable section
open Trace (Flag)
open Cert.Ref

def tag (f : Face) := (flag f).getD .V

def oldFace : Flag → Face
  | .A => .A | .a => .a | .B => .B | .b => .b | .C => .C
  | .D => .D | .d => .d | .E => .E | .G => .G | .P => .P
  | .R => .P | .T => .T | .Z => .Z
  | _ => .H

def used (j : Flag) : Prop := j ∈ [Flag.A,.a,.B,.b,.C,.D,.d,.E,.G,.P,.R]
instance (j : Flag) : Decidable (used j) := by unfold used;infer_instance

def pivot (j : Flag) := if j = .R then 24 else anchor (oldFace j)

def eraseData {n : Nat} : Pattern.Face n → Option Flag
  | some (.inl j) => some j
  | _ => none

def record (n k : Nat) :=
  (Pattern.corners (Pattern.core n ⟨k%30,Nat.mod_lt _ (by decide)⟩)).map eraseData

theorem lift_record (n : Nat) (k : Nat) (h : k < 28) :
    Pattern.corners (Pattern.core n ⟨k%30,Nat.mod_lt _ (by decide)⟩) =
      (record 1 k).map (fun f => f.map Sum.inl) := by
  have t (l : Fin 28) :
      Pattern.corners (Pattern.core n ⟨l.val%30,Nat.mod_lt _ (by decide)⟩) =
        (record 1 l.val).map (fun f => f.map Sum.inl) := by fin_cases l <;> rfl
  exact t ⟨k,h⟩

def on (i : Option Flag) (k : Nat) := k < 28 ∧ i ∈ record 1 k
instance (i : Option Flag) (k : Nat) : Decidable (on i k) := by unfold on;infer_instance

theorem support (D : Data) {f : Option Flag} {k : Nat} (h : on f k) :
    D.body.onFace (Pattern.number (n:=D.n) (f.map Sum.inl)) (D.node k) := by
  apply (D.table.meets (Pattern.core_mem ..) _).mpr
  rw [lift_record D.n k h.1]
  exact List.mem_map.mpr ⟨_,h.2,rfl⟩

theorem axes (j : Flag) (h : used j) :
    on (some j) (pivot j) ∧ on (Pattern.parentFlag j) (pivot j) := by
  cases j <;> first | decide | exact False.elim ((by decide : ¬used _) h)

theorem fixed (D : Data) (j : Flag) (h : used j) (s : ℝ) :
    (D.body.hinge (D.index j)).act s (D.node (pivot j)) = D.node (pivot j) := by
  apply D.body.fixes
  · exact (support D (axes j h).1).2
  have g : j ≠ .guard := by intro e;subst j;exact (by decide : ¬used .guard) h
  rw [D.table.fixed,Data.index,Pattern.tree_parent,Pattern.parent,ite_eq_right g]
  exact (support D (axes j h).2).2

end
end Bloom.Realize
