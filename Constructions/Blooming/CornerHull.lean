import Blooming.CornerCone
import Blooming.PlanShape

namespace Bloom.Spatial.Corner
noncomputable section
variable {n : Nat} {d : Solid n} {x y : V}

theorem straddle (h : d.contains x) (g : d.contains y)
    (t : ∀ i, d.onFace i x → d.onFace i y) :
    ∃ r : ℝ, 0 < r ∧ d.contains (x+r • (x-y)) ∧ d.contains (x-r • (x-y)) := by
  have local_step (i : Fin (n+1)) : ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r → r ≤ s →
      dot (d.plane i) (x+r • (x-y)) ≤ d.offset i ∧
      dot (d.plane i) (x-r • (x-y)) ≤ d.offset i := by
    have a := h i
    have b := g i
    rcases a.eq_or_lt with eq|lt
    · have e := (t i ⟨h,eq⟩).2
      exact ⟨1,one_pos,fun r _ _ => by
        simp [plus,mul,Solid.dot_diff,eq,e]⟩
    let z := dot (d.plane i) x - dot (d.plane i) y
    have pos := add_pos_of_nonneg_of_pos (abs_nonneg z) (show (0:ℝ)<1 by norm_num)
    refine ⟨_,div_pos (sub_pos.mpr lt) pos,fun r hr le => ?_⟩
    have cap := (le_div_iff₀ pos).mp le
    have l := mul_le_mul_of_nonneg_left (neg_le_abs z) hr.le
    have u := mul_le_mul_of_nonneg_left (le_abs_self z) hr.le
    simp only [plus,mul,Solid.dot_diff]
    change _ + r*z ≤ _ ∧ _ - r*z ≤ _
    constructor <;> linarith
  choose f pos covers using local_step
  obtain ⟨i,_,best⟩ := Finset.exists_min_image Finset.univ f
    ⟨(⟨0,Nat.succ_pos _⟩ : Fin (n+1)),Finset.mem_univ _⟩
  exact ⟨f i,pos i,fun j => (covers j _ (pos i) (best j (Finset.mem_univ _))).1,
    fun j => (covers j _ (pos i) (best j (Finset.mem_univ _))).2⟩

theorem unique (p : d.vertex x) (h : d.contains y)
    (t : ∀ i, d.onFace i x → d.onFace i y) : x = y := by
  obtain ⟨r,hr,a,b⟩ := straddle p.1 h t
  have eq := p.2 _ _ a b (by abel)
  have z : (2:ℝ) • (r • (x-y)) = 0 := by
    rw [two_smul,← add_right_inj x]
    conv => lhs; rw [← add_assoc,eq]
    abel
  have w := congrArg (fun v : V => r⁻¹ • ((2:ℝ)⁻¹ • v)) z
  apply sub_eq_zero.mp
  simpa only [inv_smul_smul₀ (two_ne_zero : (2:ℝ) ≠ 0),
    inv_smul_smul₀ hr.ne',smul_zero] using w

def Covers (d : Solid n) (L : List V) :=
  ∀ a : V, ∃ p ∈ L, ∀ q, d.contains q → dot a q ≤ dot a p

theorem dot_sum {ι : Type} (s : Finset ι) (v : ι → V) (q : V) :
    dot (∑ i ∈ s, v i) q = ∑ i ∈ s, dot (v i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,← ih]
    simp [dot];ring

variable {L : List V}
theorem exhaustive (ok : ∀ q ∈ L, d.vertex q) (h : Covers d L) (x : V) :
    x ∈ L ↔ d.vertex x := by
  refine ⟨ok x,fun vx => ?_⟩
  classical
  let s := Finset.univ.filter (fun i => d.onFace i x)
  obtain ⟨y,hy,max⟩ := h (∑ i ∈ s, d.plane i)
  have p := (ok y hy).1
  specialize max _ vx.1
  rw [dot_sum,dot_sum] at max
  have e : x = y := by
    apply unique vx p
    intro i hi
    refine ⟨p,?_⟩
    by_contra bad
    apply (not_lt_of_ge max)
    apply Finset.sum_lt_sum
    · intro j hj
      rw [((Finset.mem_filter.mp hj).2).2]
      exact p j
    · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,by rw [hi.2]; exact lt_of_le_of_ne (p i) bad⟩
  exact e.symm ▸ hy

theorem bounded (h : Covers d L) : ∃ b : ℝ, ∀ x, d.contains x → sq x ≤ b := by
  classical
  obtain ⟨q,hq,_⟩ := h 0
  obtain ⟨u,_,ub⟩ := Finset.exists_max_image L.toFinset sq ⟨q,List.mem_toFinset.mpr hq⟩
  refine ⟨sq u,fun x hx => ?_⟩
  obtain ⟨y,hy,b⟩ := h x
  have polar : sq (x-y) = sq x + sq y - 2 * dot x y := by simp [sq,dot];ring
  have a : sq x ≤ dot x y := b x hx
  linarith [nonneg (x-y),ub y (List.mem_toFinset.mpr hy)]

end
end Bloom.Spatial.Corner
