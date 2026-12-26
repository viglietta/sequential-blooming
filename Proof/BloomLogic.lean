import BloomSurface
import Blooming.SearchSource
import Blooming.ScaleWordRead
import Blooming.BitMachineEvery
import SampleEnum

namespace Bloom.Checking.Validation
open Bloom Spatial Search.Binary Search.Binary.Gen Search.Binary.Turn Plan.EmitPlane
open Geometry
open Complexity (pairWords)
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {X Y : Type} {w : X → Word} {v : Y → Word} {n : X → Nat}
  {a : ∀ x, Scheme (n x)}

private theorem enum_words {α : Type} (xs : List α) (g : α → Word) :
    xs.flatMap (fun i => pairWords (g i) []) = encodeList (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih,List.map_cons,encodeList]
    simp [pairWords]

theorem enum_fin (h : Len w n) :
    Fast w (fun x => encodeList ((List.finRange (n x)).map fun i => rep i.val)) :=
  (loop h ((idx w n).pair (Fast.const []))).change fun _ => enum_words _ _

theorem allFin (h : Len w n) {p : ∀ x, Fin (n x) → Prop}
    (k : Can (more w n) (fun y => p y.1 y.2)) :
    Can w (fun x => ∀ i, p x i) :=
  Can.all (tag:=fun _ i => rep i.val) (f:=fun y => p y.1 y.2) (enum_fin h) k

theorem anyFin (h : Len w n) {p : ∀ x, Fin (n x) → Prop}
    (k : Can (more w n) (fun y => p y.1 y.2)) :
    Can w (fun x => ∃ i, p x i) :=
  Can.any (tag:=fun _ i => rep i.val) (f:=fun y => p y.1 y.2) (enum_fin h) k

theorem cfin {i j : ∀ x, Fin (n x)} (h : Idx w i) (k : Idx w j) :
    Can w (fun x => i x = j x) :=
  (Can.bit (Idx.eq h k)).change fun _ => by simp

def Scalar (w : X → Word) (p : X → ℝ) :=
  ∃ q : X → ℚ, Q w q ∧ ∀ x, (q x : ℝ) = p x

namespace Scalar
variable {p q : X → ℝ}
theorem rational {f : X → ℚ} (h : Q w f) : Scalar w (fun x => f x) := ⟨f,h,fun _ => rfl⟩
theorem zero : Scalar w (fun _ => 0) := ⟨_,Q.const 0,fun _ => by simp⟩
theorem add (h : Scalar w p) (k : Scalar w q) : Scalar w (fun x => p x + q x) := by
  obtain ⟨_,r,a⟩ := h
  obtain ⟨_,s,b⟩ := k
  exact ⟨_,Q.add r s,fun x => by rw [Rat.cast_add,a,b]⟩
theorem sub (h : Scalar w p) (k : Scalar w q) : Scalar w (fun x => p x - q x) := by
  obtain ⟨_,r,a⟩ := h
  obtain ⟨_,s,b⟩ := k
  exact ⟨_,Q.sub r s,fun x => by rw [Rat.cast_sub,a,b]⟩
theorem mul (h : Scalar w p) (k : Scalar w q) : Scalar w (fun x => p x * q x) := by
  obtain ⟨_,r,a⟩ := h
  obtain ⟨_,s,b⟩ := k
  exact ⟨_,Q.mul r s,fun x => by rw [Rat.cast_mul,a,b]⟩
theorem lt (h : Scalar w p) (k : Scalar w q) : Can w (fun x => p x < q x) := by
  obtain ⟨f,r,a⟩ := h.sub k
  refine (Can.bit (Q.print r).sign).change ?_
  intro x
  dsimp only at a
  rw [← sub_neg,← a x,Rat.cast_lt_zero]
  simp only [Target.scalar,List.cons_append,List.headD_cons,decide_eq_true_eq]
  rw [← not_le, Rat.num_nonneg,not_le]
theorem le (h : Scalar w p) (k : Scalar w q) : Can w (fun x => p x ≤ q x) :=
  (k.lt h).not.change fun _ => not_lt
theorem eq (h : Scalar w p) (k : Scalar w q) : Can w (fun x => p x = q x) :=
  ((h.le k).and (k.le h)).change fun _ => le_antisymm_iff.symm
theorem via (h : Scalar w p) (f : Y → X) (g : Fast v (fun y => w (f y))) :
    Scalar v (fun y => p (f y)) := by
  obtain ⟨_,r,a⟩ := h
  exact ⟨_,Q.via r f g,fun y => a _⟩
end Scalar

end
end Bloom.Checking.Validation
