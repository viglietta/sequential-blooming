import SingleCut.Marked
import Bloom.DigitsWitness

namespace Bloom.SignedLocal
open SingleCut.Marked

variable {ι : Type}

abbrev Indicators (ι : Type) := Lit ι → Bool
abbrev Slack := Bool × Bool × Bool

def ports (x : ι → Bool) : Indicators ι := fun l => x l.1 == l.2

def score (X : Indicators ι) : Node ι → Nat
  | .orNode a b c => (X a).toNat + (X b).toNat + (X c).toNat
  | .andNode a b c => 2*(X a).toNat + (X b).toNat + (X c).toNat

def target : Node ι → Nat
  | .orNode .. => 5
  | .andNode .. => 6

def filler (s : Slack) := s.1.toNat + s.2.1.toNat + 2*s.2.2.toNat

def row (X : Indicators ι) (q : Bool) (v : Node ι) (s : Slack) :=
  score X v + 2*q.toNat + filler s

def supply (k : Nat) : Slack :=
  (decide (k = 1 ∨ 3 ≤ k), decide (k = 4), decide (2 ≤ k))

theorem supply_ok (k : Nat) (h : k ≤ 4) : filler (supply k) = k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem filler_bound (s : Slack) : filler s ≤ 4 := by
  have := s.1.toNat_le
  have := s.2.1.toNat_le
  have := s.2.2.toNat_le
  unfold filler
  omega

theorem score_bound (X : Indicators ι) (v : Node ι) : score X v + 2 ≤ target v := by
  cases v with
  | orNode a b c | andNode a b c =>
    have := (X a).toNat_le
    have := (X b).toNat_le
    have := (X c).toNat_le
    simp only [score,target]
    omega

theorem target_range (v : Node ι) : 5 ≤ target v ∧ target v ≤ 6 := by
  cases v <;> simp [target]

theorem row_bound (X : Indicators ι) (q : Bool) (v : Node ι) (s : Slack) :
    row X q v s ≤ 10 := by
  have := score_bound X v
  have := (target_range v).2
  have := filler_bound s
  have := q.toNat_le
  unfold row
  omega

theorem no_carry (X : Indicators ι) (q : Bool) (v : Node ι) (s : Slack) :
    row X q v s < 16 ∧ target v < 16 := by
  have := row_bound X q v s
  have := target_range v
  omega

theorem port_value (x : ι → Bool) (l : Lit ι) :
    (ports x l).toNat = incoming x l := by
  simp [ports,incoming]
  cases x l.1 <;> cases l.2 <;> rfl

theorem threshold (x : ι → Bool) (q : Bool) (v : Node ι) :
    target v ≤ score (ports x) v + 2*q.toNat + 4 ↔ q = true ∨ 2 ≤ inflow x v := by
  cases v <;> cases q <;> simp [score,port_value,target,inflow] <;> omega

def witness (X : Indicators ι) (q : Bool) (v : Node ι) :=
  supply (target v - (score X v + 2*q.toNat))

theorem complete (x : ι → Bool) (q : Bool) (v : Node ι) (h : q = true ∨ 2 ≤ inflow x v) :
    row (ports x) q v (witness (ports x) q v) = target v := by
  have := (threshold x q v).mpr h
  have := score_bound (ports x) v
  have := q.toNat_le
  rw [row,witness,supply_ok _ (by omega)]
  omega

theorem sound (x : ι → Bool) (q : Bool) (v : Node ι) (s : Slack)
    (h : row (ports x) q v s = target v) : q = true ∨ 2 ≤ inflow x v := by
  apply (threshold x q v).mp
  have := filler_bound s
  unfold row at h
  omega

theorem node (x : ι → Bool) (q : Bool) (v : Node ι) :
    (∃ s, row (ports x) q v s = target v) ↔ q = true ∨ 2 ≤ inflow x v :=
  ⟨fun ⟨s,h⟩ => sound x q v s h, fun h => ⟨_,complete x q v h⟩⟩

theorem single (x : ι → Bool) (q : Bool) (v : Node ι) :
    (∃ s, row (ports x) q v s = target v) ↔ q = true ∨ valid [v] x := by
  rw [node]
  simp [valid]

theorem graph (G : List (Node ι)) (x : ι → Bool) (q : Bool) :
    (∃ s : Fin G.length → Slack, ∀ j, row (ports x) q (G.get j) (s j) = target (G.get j)) ↔
      q = true ∨ valid G x := by
  constructor
  · rintro ⟨s,h⟩
    by_cases e : q = true
    · exact .inl e
    right
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
    exact (sound x q _ _ (h j)).resolve_left e
  · intro h
    exact ⟨fun j => witness (ports x) q (G.get j),fun j =>
      complete x q _ (h.imp_right fun u => u _ (List.get_mem G j))⟩

theorem paired_graph {n : Nat} (G : List (Node (Fin n))) (X : Logic.Reg n) (q : Bool) :
    ((∀ i, (X (i,true)).toNat + (X (i,false)).toNat = 1) ∧
      ∃ s : Fin G.length → Slack, ∀ j, row X q (G.get j) (s j) = target (G.get j)) ↔
    X = Logic.encode (Logic.read X) ∧ (q = true ∨ valid G (Logic.read X)) := by
  rw [Digits.paired]
  apply and_congr_right
  intro eq
  have same : X = ports (Logic.read X) := eq
  exact (congrArg (fun u => ∃ s : Fin G.length → Slack,
    ∀ j, row u q (G.get j) (s j) = target (G.get j)) same).to_iff.trans
      (graph G (Logic.read X) q)

end Bloom.SignedLocal
