import Blooming.DetourGraph
namespace Bloom.Signed.Detour
open MachineGraph
open SingleCut (Instance)
open Logic (Word)
variable {n k : Nat}

abbrev Steps (I : Instance n) (x y : W n k) := Count (Edge I) (fun _ _ => 1) x y
abbrev MainSteps (I : Instance n) := Count (adjacent I) (fun _ _ => 1)

variable (I : Instance n) {x y : W n k} {a : Nat}

theorem main_path {u v : Node n} (h : MainSteps I u v a) :
    Steps I (fast k u) (fast k v) a := by
  induction h with
  | stay => exact .stay _
  | step e _ ih => exact .step (lift_edge e) ih

theorem counter_step {u v : Word k} (e : Long.num v = Long.num u + 1) :
    Edge I (slow n u) (slow n v) := by
  refine .inr (.inl ⟨count_slow _,count_slow _,?_⟩)
  rw [slowR,slowR]
  exact .inr (.inl (.inr (.inr ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by rwa [Long.data_holder,Long.data_holder]⟩)))

theorem visit (h : a < 2^k) : Steps I (low n k) (slow n (Long.binary k a)) a := by
  induction a with
  | zero =>
    have e : Long.binary k 0 = fun _ => false :=
      Long.injective (by rw [Long.num_binary k 0 h,Long.num_false])
    rw [e]
    exact .stay _
  | succ a ih =>
    have lt : a < 2^k := by omega
    exact (ih lt).trans (Count.single (counter_step I
      (by rw [Long.num_binary k _ h,Long.num_binary k _ lt])))

theorem detour (k : Nat) : Steps I (source n k) (target n k) (2^k+1) := by
  have e : Long.num (k:=k) (fun _ => true) + 1 = 2^k := Long.num_true
  have h : 2^k-1 < 2^k := by omega
  have p := visit I h
  have eq : Long.binary k (2^k-1) = fun _ => true :=
    Long.injective (by rw [Long.num_binary k _ h];omega)
  rw [eq] at p
  have s : Steps I (source n k) (low n k) 1 :=
    Count.single (.inr (.inr (.inl (.inl ⟨rfl,rfl⟩))))
  have t : Steps I (high n k) (target n k) 1 :=
    Count.single (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
  rw [show 2^k+1 = 1+(2^k-1)+1 by omega]
  exact (s.trans p).trans t

def Budget (k a : Nat) :=
  (∃ l, MainSteps I (start n) (stop n) l ∧ l ≤ a) ∨ 2^k+1 ≤ a

def Reachable (x : W n k) (a : Nat) :=
  Budget I k a ∨
  (Main x ∧ ∃ l, MainSteps I (start n) (L x) l ∧ l ≤ a) ∨
  (Counter x ∧ Long.rank (R x) ≤ a)

theorem initial (k : Nat) (a : Nat) : Reachable I (source n k) a :=
  .inr (.inl ⟨main_fast _,0,by rw [fastL]; exact .stay _,Nat.zero_le _⟩)

theorem finish (h : Reachable I (target n k) a) : Budget I k a := by
  rcases h with ok|⟨_,l,p,d⟩|⟨u,_⟩
  · exact ok
  · rw [fastL] at p
    exact .inl ⟨l,p,d⟩
  · exact False.elim (exclusive (main_fast _) u)

theorem advance (e : Edge I x y) (h : Reachable I x a) : Reachable I y (a+1) := by
  by_cases ok : Budget I k a
  · left
    rcases ok with ⟨l,p,d⟩|q
    · exact .inl ⟨l,p,by omega⟩
    · exact .inr (by omega)
  rcases e with ⟨u,v,f⟩|⟨u,v,f⟩|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rcases h.resolve_left ok with ⟨_,l,p,d⟩|⟨c,_⟩
    · exact .inr (.inl ⟨v,l+1,p.trans (.single f),by omega⟩)
    · exact False.elim (exclusive u c)
  · rcases h.resolve_left ok with ⟨c,_⟩|⟨_,d⟩
    · exact False.elim (exclusive c u)
    · have le := Long.rank_le (Count.single f)
      exact .inr (.inr ⟨v,by omega⟩)
  · exact .inr (.inr ⟨count_slow _,by simp [low]⟩)
  · exact False.elim (ok (finish I h))
  · exact initial I _ _
  · rcases h.resolve_left ok with ⟨c,_⟩|⟨_,d⟩
    · exact False.elim (exclusive c (count_slow _))
    · simp only [high,slowR,Long.rank_holder,Long.num_true] at d
      exact .inl (.inr (by omega))

theorem distance (k a : Nat) : Steps I (source n k) (target n k) a ↔
    (∃ d, Flips I d ∧ d+2 ≤ a) ∨ 2^k+1 ≤ a := by
  constructor
  · intro h
    have rule {x y : W n k} {j l : Nat} (p : Steps I x y j) (u : Reachable I x l) :
        Reachable I y (l+j) := by
      induction p generalizing l with
      | stay => exact u
      | step e _ ih => rw [←Nat.add_assoc]; exact ih (advance I e u)
    have r := rule h (initial I _ 0)
    rw [Nat.zero_add] at r
    rcases finish I r with ⟨l,q,d⟩|q
    · obtain ⟨b,f,v⟩ := extract I q
      exact .inl ⟨b,f,by omega⟩
    · exact .inr q
  · have pad {z : Nat} (p : Steps I (source n k) (target n k) z) (le : z ≤ a) :
        Steps I (source n k) (target n k) a := by
      have loop (l : Nat) : Steps I (target n k) (target n k) l := by
        induction l with
        | zero => exact .stay _
        | succ l ih => exact ih.trans (Count.single loopT)
      simpa [Nat.add_sub_of_le le] using p.trans (loop (a-z))
    rintro (⟨d,f,v⟩|q)
    · exact pad (main_path I (enter I f)) v
    · exact pad (detour I k) q

end Bloom.Signed.Detour
