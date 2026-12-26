import Bloom.CertNeighbor

namespace Bloom.Cert.Ref.Sweep
open Collapsed

def Key.labels (k : Key) :=
  let l := (cycle k.moving).map label
  let r := (cycle k.fixed).map label
  (List.range 24).filter fun i =>
    decide (i ∈ l ∧ i ∈ r) && (between k.moving k.fixed).all fun f =>
      (before k.stage f).isNone || i ∈ (((List.range 24).filter (fixes f)).map label)

def Key.remaining (k : Key) :=
  k.labels.filter fun i => i ∈ (((List.range 24).filter (fixes k.hinge)).map label)

def proved := allPairs.filter fun k => k ∉ Collapsed.pending

def classified (l : Leaf) :=
  (l.common.all fun i => label i ∈ l.key.labels) &&
  (l.residual.all fun i => label i ∈ l.key.remaining) &&
  decide (l.part ≠ .last ∨ l.common = [])

def validated (r : Rule) :=
  let e := r.base :: r.second.toList
  (e.all fun i => i ∈ r.key.labels) && decide (r.base ∈ r.key.remaining) &&
    (decide (r.key.fixed ≠ .H ∧ direct r.key = false) ||
      e.all fun i => i ∈ r.key.remaining)

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

theorem classification : leaves.all classified = true ∧
    rules.all validated = true ∧ neighbors.all validated = true := by decide +kernel

def counts (f : Key → List Nat) (n : Nat) := (proved.filter fun k => (f k).length = n).length

theorem inventory : proved.length = 287 ∧ proved.Nodup ∧
    counts Key.remaining 0 = 248 ∧ counts Key.remaining 1 = 23 ∧ counts Key.remaining 2 = 16 ∧
    (proved.filter fun k => k.remaining.length = 2 ∧ direct k = false) =
      [⟨6,.C,.H⟩, ⟨8,.C,.H⟩] := by decide +kernel

end Bloom.Cert.Ref.Sweep
