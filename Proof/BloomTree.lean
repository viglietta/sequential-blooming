import BloomDecode

namespace Bloom.Target.Syntax
open Search Search.Binary

variable {n : Nat}
abbrev Parents (n : Nat) := Fin n → Face n
def up (p : Parents n) (f : Face n) : Face n := Fin.cases 0 p f
def climb (p : Parents n) : Nat → Face n → Face n
  | 0, f => f
  | k+1, f => climb p k (up p f)

def rooted (p : Parents n) := ∀ f, climb p n f = 0

private theorem climb_root (p : Parents n) (k : Nat) : climb p k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem tree_rooted (t : Tree n) : rooted t.parent := by
  intro f
  have h := t.once f
  have len : (t.path f).length ≤ n := by
    have ht := h.length_le_of_subset (l₂:=List.finRange n) (by intro i _; simp)
    simpa using ht
  suffices ∀ k, (t.path f).length ≤ k → climb t.parent k f = 0 from this n len
  apply t.visit (P := fun g => ∀ k, (t.path g).length ≤ k → climb t.parent k g = 0)
  · exact fun k _ => climb_root _ k
  intro i ih k hk
  rw [t.step,List.length_append,List.length_singleton] at hk
  cases k with
  | zero => omega
  | succ k => exact ih k (by omega)

private def walk (p : Parents n) : Nat → Face n → List (Fin n)
  | 0, _ => []
  | k+1, f => Fin.cases [] (fun i => walk p k (p i) ++ [i]) f

private theorem stable (p : Parents n) (k : Nat) (f : Face n) (h : climb p k f = 0) :
    walk p (k+1) f = walk p k f := by
  induction k generalizing f with
  | zero =>
    change f = 0 at h
    subst f
    rfl
  | succ k ih =>
    cases f using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg (fun xs => xs ++ [i]) (ih (p i) h)

def tree (p : Parents n) (h : rooted p) : Tree n where
  parent := p
  path := walk p (n+1)
  root := rfl
  step i := by
    rw [stable _ n (p i) (h (p i))]
    rfl

def Fields.record (d : Fields) (h : rooted d.raw.parent) : Record where
  n := d.n
  packet := ⟨d.raw.data,tree d.raw.parent h⟩
  vertices := d.vs

theorem Fields.record_word (d : Fields) (h : rooted d.raw.parent) :
    (d.record h).word = d.word := by
  simp only [Record.word,Fields.record,code,Fields.word,table,List.append_assoc]
  rfl

theorem canonical (w : Word) :
    (decode w).word = w ∧ rooted (decode w).raw.parent ↔ ∃ x : Record, x.word = w := by
  constructor
  · rintro ⟨eq,h⟩
    exact ⟨(decode w).record h, ((decode w).record_word h).trans eq⟩
  rintro ⟨x,rfl⟩
  rw [decode_word]
  exact ⟨fields_word x, tree_rooted x.packet.tree⟩

end Bloom.Target.Syntax
