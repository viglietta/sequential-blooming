import Blooming.JobData
import Blooming.BitMachineRows

namespace Bloom.Search.Binary.Turn.Job
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → Job}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

open RealSpace

variable {m : Mode} {t : X → Test}

def Member (j : X → Job) (m : Mode) (t : X → Test) :=
  ∀ x, ∃ q ∈ systems (j x).d.packet m (j x).s (j x).i, t x ∈ q

theorem gates (ht : Member j m t) (x : X) : (t x).gate.length ≤ 14 := by
  obtain ⟨_,hq,e⟩ := ht x
  exact (Budget.input _ _ _ hq _ e).1

theorem small (ht : Member j m t) (x : X) : (t x).small := by
  obtain ⟨q,hq,e⟩ := ht x
  exact ((bounds _ _ _ _).2 q hq).2 _ e

theorem fromHeight {a : X → K} (hj : Fast w (fun x => (j x).word))
    (h : ∀ x, Budget.Scalar (j x).d.packet (a x) (Budget.inputHeight (j x).n))
    (r : Local w a) : Scalar w a (fun x => Budget.roots (j x).d.packet) := by
  refine Scalar.of_short r (dictionary hj) (fun x => (h x).2.1) ?_
  obtain ⟨f,hf,e⟩ := size hj
  obtain ⟨c,k,u⟩ := polyTime_output_length hf
  have p := PolynomialBound.constant
  refine ⟨_,(p 514).mul ((p 24).add ((p 16).mul (.power c k))),fun x => (h x).1.trans ?_⟩
  have v := u (w x)
  rw [e] at v
  simp only [rep,List.length_replicate] at v
  exact Nat.mul_le_mul_left 514 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 v) 24)

theorem value (hj : Fast w (fun x => (j x).word)) (ht : Member j m t)
    (i : Nat) (hi : i ≤ 16) (r : Local w (fun x => (t x).value.code.get i)) :
    Scalar w (fun x => (t x).value.code.get i) (fun x => Budget.roots (j x).d.packet) := by
  refine fromHeight hj (fun x => ?_) r
  obtain ⟨_,hq,e⟩ := ht x
  exact (Budget.input _ _ _ hq _ e).2.1.2 i (by omega)

theorem gate (hj : Fast w (fun x => (j x).word)) (ht : Member j m t)
    (k i : Nat) (hi : i ≤ 16) (r : Local w (fun x => (condAt (t x) k).2.code.get i)) :
    Scalar w (fun x => (condAt (t x) k).2.code.get i) (fun x => Budget.roots (j x).d.packet) := by
  refine fromHeight hj (fun x => ?_) r
  obtain ⟨_,hq,e⟩ := ht x
  by_cases good : k < (t x).gate.length
  · have mem : condAt (t x) k ∈ (t x).gate := by
      simp only [condAt,List.getElem?_eq_getElem good,Option.getD_some]
      exact List.getElem_mem _
    exact ((Budget.input _ _ _ hq _ e).2.2 _ mem).2 i (by omega)
  · simp only [condAt,List.getElem?_eq_none (Nat.le_of_not_lt good),Option.getD_none]
    exact Budget.expr_cost (k:=24+16*(j x).n) Budget.Expr.z i (by omega)

end Bloom.Search.Binary.Turn.Job
