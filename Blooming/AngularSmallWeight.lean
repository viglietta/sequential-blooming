import Blooming.AngularSmallScale

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}

open Scale MachineGraph Logic
variable {m : Nat} {A : Type} {v : Test m A} {t c : ℝ}

def width (v : Test m A) : Slot m A → ℝ
  | .aux j => v.weight (.inr (.inr j))
  | _ => M v

def allowance (v : Test m A) (t : ℝ) (i : Fin (N v)) :=
  eps t * width v (slotAt v i)

theorem list_total (v : Test m A) : ((slots v).map (width v)).sum = weightTotal v := by
  simp only [slots,List.map_append,List.map_map,Function.comp_def,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,width,List.map_const',
    List.sum_replicate,nsmul_eq_mul,pairs_length,weightTotal,auxTotal,sumBits,
    Nat.cast_list_sum,ite_true]
  push_cast
  ring

theorem width_total (v : Test m A) (t : ℝ) :
    Mesh.sumTo (allowance v t) (N v) = sigma (weightTotal v) t := by
  have p (k : Nat) (h : k ≤ N v) : Mesh.sumTo (allowance v t) k =
      (((slots v).take k).map (fun u => eps t * width v u)).sum := by
    induction k with
    | zero => simp [Mesh.sumTo]
    | succ k ih =>
      have u : k < (slots v).length := by rw [slots_length]; exact h
      rw [Mesh.sumTo,dite_eq_left (show k < N v from h),ih (Nat.le_of_succ_le h),
        List.take_succ_eq_append_getElem u,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton]
      rfl
  rw [p _ le_rfl,List.take_of_length_le (slots_length v).le,List.sum_map_mul_left,list_total,sigma]

theorem uniform {f : Mesh.Frame (N v)} (z : Small (scaleBudget v) c t)
    (tiny : c ≤ 1/4096) (steps : ∀ i, f.β i ≤ allowance v t i) :
    f.Small 1 (kappa t) :=
  Mesh.within_budget (by norm_num) (by norm_num) z tiny (ranges v).2.1
    ((Mesh.compare steps _).trans (width_total v t).le)

open Compact Compact.Emit

theorem from_steps (d : Fixed) {r : Raw (N (register d))} {f : Mesh.Frame (N (register d))}
    {a : Axes} (s : r.Signs) (e : Matches a r f (kappa t))
    (z : Small (scaleBudget (register d)) c t) (tiny : c ≤ 1/4096)
    (steps : ∀ i, f.β i ≤ allowance (register d) t i) :
    (Spare.weight (register d) (spare d.m d.G.length) : ℝ) *
      (AngleFraction.selectorTangent (register d) s.body)^2 ≤ 1/4 :=
  small d s e (uniform z tiny steps) z

end
end Bloom.Angular.Fan
