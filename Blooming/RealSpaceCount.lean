import Blooming.RealSpaceFormula

namespace Bloom.Search.RealSpace.Formula
open Polynomial SignType Classical
noncomputable section

def weight : Formula → ℤ
  | .pos _ => 2
  | .conj a b => a.weight * b.weight
  | .neg a => a.weight

def applyTo (h : ℝ[X]) : Formula → (ℝ[X] → ℤ) → ℝ[X] → ℤ
  | .pos p, H, q => H ((p*q)%h) + H ((p*p*q)%h)
  | .conj a b, H, q => b.applyTo h (a.applyTo h H) q
  | .neg a, H, q => a.weight * H q - a.applyTo h H q

def query (p q : ℝ[X]) : ℤ :=
  sturmSignVariations p (derivative p * q)
    (fun s => sign ((-1) ^ s.natDegree * s.leadingCoeff)) -
    sturmSignVariations p (derivative p * q) (sign ∘ leadingCoeff)

def count (a : Formula) (p : ℝ[X]) := a.applyTo p (query p) 1

theorem weight_pos (a : Formula) : 0 < a.weight := by
  induction a with
  | pos => exact (by decide : (0:ℤ)<2)
  | conj a b x y => exact mul_pos x y
  | neg a x => exact x

def mask (a : Formula) (x : ℝ) := if a.run x then a.weight else 0

private def tally (S : Finset ℝ) (g : ℝ → ℤ) (q : ℝ[X]) :=
  ∑ x ∈ S, g x * (sign (q.eval x) : ℤ)

private theorem tally_ok (a : Formula) (d : ℝ[X]) (g : ℝ → ℤ) :
    a.applyTo d (tally d.roots.toFinset g) = tally d.roots.toFinset (fun x => g x * a.mask x) := by
  induction a generalizing g with
  | pos p =>
    funext q
    unfold tally
    simp only [applyTo,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : d.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    simp only [eval_mod_eq_self_of_root hx',mask,run,weight,eval_mul,sign_mul,SignType.coe_mul]
    rcases lt_trichotomy (p.eval x) 0 with h|h|h
    · simp [sign_neg h,not_lt.mpr h.le]
    · simp [h]
    simp [sign_pos h,h]
    ring
  | neg a h =>
    funext q
    rw [applyTo,h]
    simp only [tally,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases e : a.run x <;> simp [mask,run,weight,e] <;> ring
  | conj a b h k =>
    funext q
    rw [applyTo,h,k]
    have eq : (fun x => g x * a.mask x * b.mask x) =
        (fun x => g x * (a.conj b).mask x) := by
      funext x
      by_cases u : a.run x <;> by_cases v : b.run x <;> simp [mask,run,weight,u,v,mul_assoc]
    rw [eq]

theorem count_eq (a : Formula) (p : ℝ[X]) :
    count a p = a.weight * ((p.roots.toFinset.filter a.run).card : ℤ) := by
  have h : query p = tally p.roots.toFinset (fun _ => 1) := by
    funext q
    rw [query,← tarskiQueryOn_univ_eq_sturmSignVariations_sub]
    simp [tarskiQueryOn,tally]
  rw [count,h,tally_ok]
  simp only [tally,eval_one,sign_one,SignType.coe_one,mul_one,one_mul]
  simp [mask,← Finset.sum_filter,mul_comm]

theorem count_pos (a : Formula) (p : ℝ[X]) :
    0 < count a p ↔ ∃ x ∈ p.roots.toFinset, a.run x := by
  rw [count_eq,mul_pos_iff_of_pos_left (weight_pos a)]
  simp [Finset.card_pos,Finset.Nonempty]

end
end Bloom.Search.RealSpace.Formula
