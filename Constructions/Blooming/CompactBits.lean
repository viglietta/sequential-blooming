import Blooming.CompactGraph

namespace Bloom.Compact
open Logic (Pair Word)
open Digits (Column)
variable {m n : Nat} {α : Type}

def Uses (cs : Column.Table α) (i : α) := ∃ c ∈ cs, i ∈ c.labels

theorem Uses.left {cs : Column.Table α} {i : α} (h : Uses cs i) (ds : Column.Table α) :
    Uses (cs ++ ds) i := by
  obtain ⟨c,p,q⟩ := h
  exact ⟨_,List.mem_append_left _ p,q⟩

theorem Uses.right {cs : Column.Table α} {i : α} (h : Uses cs i) (ds : Column.Table α) :
    Uses (ds ++ cs) i := by
  obtain ⟨c,p,q⟩ := h
  exact ⟨_,List.mem_append_right _ p,q⟩

variable (G : Net m) (a b : Word m)
theorem covers_pair (p : Pair (m+2) → α) (s : Side m G.length → α) (i : Pair (m+2)) :
    Uses (side G a b p s) (p i) := by
  unfold side
  apply Uses.left
  apply Uses.left
  apply Uses.left
  apply Uses.right
  rcases i with ⟨j,d⟩
  refine ⟨_,List.mem_map_of_mem (List.mem_finRange j),?_⟩
  cases d <;> simp [pairCol]

theorem covers_aux (p : Pair (m+2) → α) (s : Side m G.length → α) (i : Side m G.length) :
    Uses (side G a b p s) (s i) := by
  unfold side
  rcases i with ⟨j,d⟩|(⟨j,d⟩|⟨⟩)
  · apply Uses.left
    apply Uses.left
    apply Uses.right
    refine ⟨_,List.mem_map_of_mem (List.mem_finRange j),?_⟩
    cases d <;> cases G.get j <;> simp [gateCol]
  · cases d
    · apply Uses.left
      apply Uses.right
      exact ⟨_,List.mem_map_of_mem (List.mem_finRange j),by simp [pinCol]⟩
    apply Uses.right
    exact ⟨_,List.mem_map_of_mem (List.mem_finRange j),by simp [pinCol]⟩
  apply Uses.left
  apply Uses.left
  apply Uses.left
  apply Uses.left
  exact ⟨_,List.mem_cons_self,by simp [tagCol]⟩

theorem covered (i : Site m G.length) : Uses (table G a b) i := by
  unfold table low
  rcases i with x|(y|(s|(t|(⟨j,d⟩|⟨⟩))))
  · exact (((covers_pair G a b X A x).left _).left _).left _
  · exact (((covers_pair G a b Y B y).right _).left _).left _
  · exact (((covers_aux G a b X A s).left _).left _).left _
  · exact (((covers_aux G a b Y B t).right _).left _).left _
  · apply Uses.left
    apply Uses.right
    refine ⟨_,List.mem_map_of_mem (List.mem_finRange j),?_⟩
    cases d <;> simp [agreement,R,H]
  apply Uses.right
  exact ⟨_,List.mem_cons_self,List.mem_cons_self⟩

theorem weight_positive (i : Site m G.length) : 0 < (test G a b).weight i :=
  Column.coeff_positive _ _ (covered G a b i)

def budget (m n : Nat) := 29*m + 8*n + 35

theorem decimal_bound (f : Column (Site m G.length) → Nat)
    (small : ∀ c, f c ≤ c.labels.length) :
    Column.numeral f (table G a b) < 2 ^ budget m G.length := by
  have high : f (top m G.length) ≤ m+3 := by
    simpa [top] using small (top m G.length)
  have h (cs : Column.Table (Site m G.length)) (hcs : Safe cs) :
      Column.numeral f (cs ++ [top m G.length]) < 2 ^ (4*cs.length + (m+3)) := by
    induction cs with
    | nil =>
      simp only [List.nil_append,Column.numeral,Nat.mul_zero,Nat.add_zero,List.length_nil,
        Nat.zero_add]
      exact Nat.lt_of_le_of_lt high Nat.lt_two_pow_self
    | cons c cs ih =>
      specialize ih (fun d hd => hcs _ (List.mem_cons_of_mem _ hd))
      have low := Nat.le_trans (small c) (hcs _ List.mem_cons_self).2
      rw [List.cons_append,Column.numeral,List.length_cons,
        show 4*(cs.length+1)+(m+3) = 4 + (4*cs.length+(m+3)) by omega,Nat.pow_add]
      omega
  have e : budget m G.length = 4*(low G a b).length + (m+3) := by
    rw [low_length,budget]
    omega
  rw [e]
  exact h _ (low_safe G a b)

theorem weight_bits (i : Site m G.length) :
    (test G a b).weight i < 2 ^ budget m G.length :=
  by
    unfold test
    simp only [Column.coeff]
    apply decimal_bound
    intro c
    letI : BEq (Site m G.length) := instBEqOfDecidableEq
    exact List.count_le_length

theorem total_bits : Logic.K (test G a b) < 2 ^ budget m G.length := by
  unfold Logic.K
  rw [decimal]
  apply decimal_bound
  exact fun c => Column.value_bound _ c

theorem size (ha : SingleCut.Marked.valid G a) (hb : SingleCut.Marked.valid G b) :
    Logic.K (test G a b) < 2 ^ budget m G.length ∧
    (test G a b).T < 2 ^ budget m G.length ∧
    ∀ i, 0 < (test G a b).weight i ∧ (test G a b).weight i < 2 ^ budget m G.length :=
  ⟨total_bits G a b,Nat.lt_of_le_of_lt (graph G a b ha hb).bounded (total_bits G a b),
    fun i => ⟨weight_positive G a b i,weight_bits G a b i⟩⟩

end Bloom.Compact
