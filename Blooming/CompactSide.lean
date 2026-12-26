import Blooming.CompactBase

namespace Bloom.Compact
open Logic (Pair Reg Word encode read)
open Digits (Column)
open SingleCut.Marked (valid incoming inflow)
variable {m n : Nat} {α : Type}

def Hits (w : α → Bool) (cs : Column.Table α) := ∀ c ∈ cs, Column.value w c = c.digit
def Safe (cs : Column.Table α) := ∀ c ∈ cs, c.digit ≤ c.labels.length ∧ c.labels.length ≤ 6

theorem hits_map (w : α → Bool) (f : Fin n → Column α) :
    Hits w ((List.finRange n).map f) ↔ ∀ j, Column.value w (f j) = (f j).digit := by
  simp [Hits]

theorem hits_append (w : α → Bool) (a b : Column.Table α) :
    Hits w (a ++ b) ↔ Hits w a ∧ Hits w b := by
  simp only [Hits,List.forall_mem_append]

def port (p : Pair (m+2) → α) (l : Pair m) := p (pos l.1,l.2)

def gateCol (p : Pair (m+2) → α) (s : Side m n → α) (j : Fin n)
    (v : SingleCut.Marked.Node (Fin m)) : Column α :=
  let u := s (.inl (j,false))
  let w := s (.inl (j,true))
  match v with
  | .orNode a b c => ⟨[port p a,port p b,port p c,u,w],3⟩
  | .andNode a b c => ⟨[port p a,port p a,port p b,port p c,u,w],4⟩

def required : SingleCut.Marked.Node (Fin m) → Nat
  | .orNode .. => 3
  | .andNode .. => 4

def infl (x : Word m) := SignedLocal.score (SignedLocal.ports x)

theorem gap (x : Word m) (v : SingleCut.Marked.Node (Fin m)) :
    infl x v ≤ required v ∧
    (required v ≤ infl x v + 2 ↔ 2 ≤ inflow x v) := by
  have h := SignedLocal.score_bound (SignedLocal.ports x) v
  unfold infl
  cases v <;> simp only [SignedLocal.score,SignedLocal.port_value,
    SignedLocal.target,inflow,required] at * <;> omega

def fill (k : Nat) (b : Bool) := if b then decide (2 ≤ k) else decide (1 ≤ k)
theorem fill_ok (k : Nat) (l : k ≤ 2) : (fill k false).toNat + (fill k true).toNat = k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

def pairCol (p : Pair (m+2) → α) (i : Fin (m+2)) : Column α :=
  ⟨[p (i,true),p (i,false)],1⟩
def tagCol (p : Pair (m+2) → α) (s : Side m n → α) : Column α :=
  ⟨[p (first m,true),p (second m,true),s (.inr (.inr ()))],1⟩
def tag (m : Nat) (d : Bool) := if d then second m else first m
def pinCol (p : Pair (m+2) → α) (s : Side m n → α) (d : Bool) (x : Word m)
    (i : Fin m) : Column α :=
  ⟨[p (tag m d,true),p (pos i,!(x i)),s (.inr (.inl (i,d)))],1⟩

def side (G : Net m) (a b : Word m) (p : Pair (m+2) → α) (s : Side m G.length → α) :=
  [tagCol p s] ++
  (List.finRange (m+2)).map (pairCol p) ++
  (List.finRange G.length).map (fun j => gateCol p s j (G.get j)) ++
  (List.finRange m).map (pinCol p s false a) ++
  (List.finRange m).map (pinCol p s true b)

section
variable (G : Net m) (a b : Word m) (p : Pair (m+2) → α) (s : Side m G.length → α)

theorem side_length : (side G a b p s).length = 1 + (m+2) + G.length + m + m := by
  simp [side]
  omega

theorem side_safe : Safe (side G a b p s) := by
  unfold Safe side
  simp only [List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map]
  refine ⟨⟨⟨⟨by simp [tagCol],by simp [pairCol]⟩,?_⟩,by simp [pinCol]⟩,by simp [pinCol]⟩
  intro j _
  cases G.get j <;> simp [gateCol]

theorem hits_side (w : α → Bool) :
    Hits w (side G a b p s) ↔
      (((Column.value w (tagCol p s) = 1 ∧ w ∘ p = encode (read (w ∘ p))) ∧
       (∀ j, Column.value w (gateCol p s j (G.get j)) = required (G.get j))) ∧
       (∀ i, Column.value w (pinCol p s false a i) = 1)) ∧
       (∀ i, Column.value w (pinCol p s true b i) = 1) := by
  have tagOk : Hits w [tagCol p s] ↔ Column.value w (tagCol p s) = 1 := by
    simp [Hits,tagCol]
  have g (j : Fin G.length) : (gateCol p s j (G.get j)).digit = required (G.get j) := by
    cases G.get j <;> rfl
  simp only [side,hits_append,hits_map,tagOk,g]
  rw [← Digits.paired]
  simp [pairCol,pinCol,Column.value]

end

end Bloom.Compact
