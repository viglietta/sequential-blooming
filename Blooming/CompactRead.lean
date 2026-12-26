import Blooming.CompactFields

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Bridge Complexity ConvexUnfolding
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open Latch (Signed)
variable {D : Type} {w : D → Word} {n : D → Nat}

structure Port (w : D → Word) {n : D → Nat} (a : ∀ x, Fin (n x) × Bool) : Prop where
  index : Len w (fun x => (a x).1.val)
  sign : Bit w (fun x => (a x).2)

structure Row (w : D → Word) {n : D → Nat} (a : ∀ x, Signed (n x)) : Prop where
  tag : Bit w (fun x => kind (a x))
  gate1 : Port w (fun x => left (a x))
  gate2 : Port w (fun x => center (a x))
  gate3 : Port w (fun x => right (a x))

structure Data (w : D → Word) {n : D → Nat} (G : ∀ x, Net (n x)) : Prop where
  number : Len w (fun x => (G x).length)
  nodes : Fast w (fun x => (G x).flatMap NCLWord.node)

theorem first {b : D → Bool} {u : D → Word} (h : Fast w (fun x => b x :: u x)) :
    Bit w b := (h.take (Len.const 1)).change fun _ => rfl

theorem from_lit {a : ∀ x, Fin (n x) × Bool} {u : D → Word}
    (h : Fast w (fun x => NCLWord.literal (a x) ++ u x)) :
    Port w a ∧ Fast w u := by
  have v : Fast w (fun x => NCLWord.unary (a x).1.val ++ u x) := h.tail
  have s : Fast w (fun x => (a x).2 :: (NCLWord.unary (a x).1.val ++ u x)) := h
  exact ⟨⟨start_length v,first s⟩,suffix v⟩

theorem triple {a : ∀ x, Signed (n x)} {u : D → Word}
    (h : Fast w (fun x => NCLWord.node (a x) ++ u x)) : Row w a := by
  simp only [printed] at h
  have b := first h
  have t := h.tail
  simp only [List.tail_cons] at t
  obtain ⟨l,s⟩ := from_lit t
  obtain ⟨c,r⟩ := from_lit s
  exact ⟨b,l,c,(from_lit r).1⟩

theorem Data.row {G : ∀ x, Net (n x)} (d : Data w G) (j : ∀ x, Fin (G x).length)
    (i : Len w (fun x => (j x).val)) : Row w (fun x => (G x).get (j x)) := by
  choose t ht using fun x => read_at (G x) (j x)
  exact triple (u:=t) ((d.nodes.iter shrink i).change ht)

theorem Port.shifted {a : ∀ x, Fin (n x) × Bool} (p : Port w a) :
    Fast w (fun x => NCLWord.literal (Latch.shift (a x))) :=
  p.sign.cat (p.index.add (Len.const 2)).code

theorem Row.shifted {a : ∀ x, Signed (n x)} (p : Row w a) :
    Fast w (fun x => NCLWord.node (Latch.rename (a x))) := by
  apply Fast.change (p.tag.cat ((p.gate1.shifted.cat p.gate2.shifted).cat p.gate3.shifted))
  intro x
  dsimp only
  cases a x <;> rfl

theorem Data.shifted {G : ∀ x, Net (n x)} (d : Data w G) :
    Fast w (fun x => ((G x).map Latch.rename).flatMap NCLWord.node) := by
  let k x := (G x).length
  have r : Data (Search.Binary.Gen.more w k) (fun x => G x.1) :=
    ⟨d.number.lift k,d.nodes.lift k⟩
  have q := (r.row (fun x => x.2) (idx w k)).shifted
  apply Fast.change (loop d.number q)
  intro x
  rw [List.flatMap_map]
  exact flatten (G x) (fun v => NCLWord.node (Latch.rename v))

end Bloom.Compact.Emit
