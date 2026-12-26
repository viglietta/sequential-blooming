import Blooming.RealSpace
import Blooming.RealSpaceImports

namespace Bloom.Search.RealSpace
open Spatial Polynomial
noncomputable section

def P.poly : P → ℝ[X]
  | c k => C k.val
  | T => X
  | add x y => x.poly + y.poly
  | sub x y => x.poly - y.poly
  | mul x y => x.poly * y.poly

theorem P.poly_eval (p : P) (t : Time) : p.poly.eval t.val = p.val t := by
  induction p <;> simp [P.poly,P.val, *]

theorem P.degree (p : P) : p.poly.natDegree ≤ p.deg := by
  induction p with
  | c => simp [poly,deg]
  | T => simp [poly,deg]
  | add p q hp hq => exact (natDegree_add_le p.poly q.poly).trans (max_le_max hp hq)
  | sub p q hp hq => exact (natDegree_sub_le p.poly q.poly).trans (max_le_max hp hq)
  | mul p q hp hq => exact (natDegree_mul_le).trans (Nat.add_le_add hp hq)

inductive Formula where
  | pos (p : ℝ[X])
  | conj (a b : Formula)
  | neg (a : Formula)

namespace Formula

def run : Formula → ℝ → Prop
  | .pos p, t => 0 < p.eval t
  | .conj a b, t => a.run t ∧ b.run t
  | .neg a, t => ¬a.run t

def factors : Formula → List ℝ[X]
  | .pos p => if p = 0 then [] else [p]
  | .conj a b => a.factors ++ b.factors
  | .neg a => a.factors

def Small (u : Formula) := ∀ p ∈ u.factors, p.natDegree ≤ 16

theorem factors_ne (a : Formula) : ∀ p ∈ a.factors, p ≠ 0 := by
  induction a with
  | pos p => by_cases h : p = 0 <;> simp [factors,h]
  | conj a b l r => exact List.forall_mem_append.mpr ⟨l,r⟩
  | neg a h => exact h

private theorem same {a b x y : ℝ} {p : ℝ[X]}
    (nz : ∀ z ∈ Set.Ioo a b, p.eval z ≠ 0)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (h : 0 < p.eval x) : 0 < p.eval y := by
  by_contra! e
  rcases le_total x y with le|le
  · obtain ⟨z,⟨l,u⟩,hz⟩ := intermediate_value_Icc' le (p.continuous.continuousOn)
      (show (0:ℝ) ∈ Set.Icc (p.eval y) (p.eval x) from ⟨e,h.le⟩)
    exact nz z ⟨hx.1.trans_le l,u.trans_lt hy.2⟩ hz
  obtain ⟨z,⟨l,u⟩,hz⟩ := intermediate_value_Icc le (p.continuous.continuousOn)
    (show (0:ℝ) ∈ Set.Icc (p.eval y) (p.eval x) from ⟨e,h.le⟩)
  exact nz z ⟨hy.1.trans_le l,u.trans_lt hx.2⟩ hz

theorem stable (u : Formula) (a b : ℝ)
    (nz : ∀ z ∈ Set.Ioo a b, ∀ p ∈ u.factors, p.eval z ≠ 0) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, u.run x → u.run y := by
  induction u with
  | pos p =>
    by_cases h : p = 0
    · simp [run,h]
    exact fun _ hx _ hy => same (p:=p) (fun z hz => nz z hz p (by simp [factors,h])) hx hy
  | conj u v l r =>
    intro x hx y hy h
    exact ⟨l (fun z hz p hp => nz z hz p (List.mem_append_left _ hp)) x hx y hy h.1,
      r (fun z hz p hp => nz z hz p (List.mem_append_right _ hp)) x hx y hy h.2⟩
  | neg u l => exact fun x hx y hy h w => h (l nz y hy x hx w)

end Formula
end
end Bloom.Search.RealSpace
