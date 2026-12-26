import Blooming.CompactLatch
import Blooming.SearchNumbers
import Bridge.NCLWord

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Bridge Complexity ConvexUnfolding
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open Latch (Signed)
variable {D : Type} {w u : D → Word} {k n : D → Nat}

def after (v : Word) := v.drop (Search.Binary.count v + 1)
def skipPort (v : Word) := after v.tail
def skipNode (v : Word) := skipPort (skipPort (skipPort v.tail))

theorem after_time (h : Fast w u) : Fast w (fun x => after (u x)) :=
  h.drop (h.tally.add (Len.const 1))

theorem after_unary (k : Nat) (v : Word) : after (NCLWord.unary k ++ v) = v := by
  change after (Search.Binary.unary k ++ v) = v
  rw [after,Search.Binary.count_unary,← Search.Binary.unary_length,List.drop_left]

theorem start_length {v : D → Word} (h : Fast w (fun x => NCLWord.unary (k x) ++ v x)) :
    Len w k := h.tally.change (fun x => by
  change SectionI.Reg.rep (Search.Binary.count (Search.Binary.unary (k x) ++ v x)) = _
  rw [Search.Binary.count_unary])

theorem suffix {v : D → Word} (h : Fast w (fun x => NCLWord.unary (k x) ++ v x)) :
    Fast w v := (after_time h).change fun _ => after_unary _ _

theorem skip_port (h : Fast w u) : Fast w (fun x => skipPort (u x)) := after_time h.tail

theorem skip_spec {n : Nat} (p : Fin n × Bool) (v : Word) :
    skipPort (NCLWord.literal p ++ v) = v := after_unary _ _

theorem shrink : Shrink skipNode where
  time := (skip_port (skip_port (skip_port (Fast.self (fun x : Word => x)).tail))).done
  size v := by simp [skipNode,skipPort,after]

def kind {n : Nat} : Signed n → Bool
  | .orNode .. => false
  | .andNode .. => true
def left {n : Nat} : Signed n → Fin n × Bool
  | .orNode a _ _ | .andNode a _ _ => a
def center {n : Nat} : Signed n → Fin n × Bool
  | .orNode _ b _ | .andNode _ b _ => b
def right {n : Nat} : Signed n → Fin n × Bool
  | .orNode _ _ c | .andNode _ _ c => c

theorem printed {n : Nat} (v : Signed n) (t : Word) :
    NCLWord.node v ++ t = kind v :: (NCLWord.literal (left v) ++
      (NCLWord.literal (center v) ++ (NCLWord.literal (right v) ++ t))) := by
  cases v <;> simp [NCLWord.node,left,center,right,kind,List.append_assoc]

theorem skip_node {n : Nat} (v : Signed n) (t : Word) :
    skipNode (NCLWord.node v ++ t) = t := by
  rw [printed,skipNode,List.tail_cons,skip_spec,skip_spec,skip_spec]

theorem read_at {n : Nat} (G : Net n) (i : Fin G.length) :
    ∃ tail, iter skipNode i.val (G.flatMap NCLWord.node) = NCLWord.node (G.get i) ++ tail := by
  induction G with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
    cases i using Fin.cases with
    | zero => exact ⟨_,rfl⟩
    | succ i =>
      rw [List.flatMap_cons,Fin.val_succ,iter,skip_node]
      exact ih i

theorem flatten {n : Nat} (G : Net n) (f : Signed n → Word) :
    ((List.finRange G.length).flatMap fun i => f (G.get i)) = G.flatMap f := by
  induction G with
  | nil => rfl
  | cons v vs ih =>
    change ((List.finRange (vs.length+1)).flatMap fun i => f ((v::vs).get i)) = _
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      List.flatMap_cons,← ih]
    rfl

end Bloom.Compact.Emit
