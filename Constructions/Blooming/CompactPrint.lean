import Blooming.CompactDecimal

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Bridge Complexity ConvexUnfolding
open SectionE.RegisteredPairMaps SectionF.RegisteredListFold
open SectionI.Reg (rep)
open Digits (Column)
variable {m n : Nat}

def merge {A B : Type} (a : A → Word) (b : B → Word) : A ⊕ B → Word
  | .inl x => false::a x
  | .inr y => true::b y

def pairName (i : Logic.Pair m) : Word := i.2 :: rep i.1.val
def sideName : Side m n → Word := merge pairName (merge pairName (fun _ => []))
def name : Site m n → Word :=
  merge pairName (merge pairName (merge sideName (merge sideName
    (merge pairName (fun _ => [])))))

theorem inj_merge {A B : Type} {a : A → Word} {b : B → Word} (ha : Function.Injective a)
    (hb : Function.Injective b) : Function.Injective (merge a b) := by
  rintro (x|y) (u|v) h <;> simp [merge,ha.eq_iff,hb.eq_iff] at h ⊢ <;> assumption

theorem inj_pair : Function.Injective (pairName (m:=m)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  obtain ⟨rfl,h⟩ := List.cons.inj h
  have e : i = j := Fin.ext (by simpa [rep] using congrArg List.length h)
  rw [e]

theorem inj_side : Function.Injective (sideName (m:=m) (n:=n)) :=
  inj_merge inj_pair (inj_merge inj_pair (fun _ _ _ => Subsingleton.elim _ _))

theorem unique_name : Function.Injective (name (m:=m) (n:=n)) :=
  inj_merge inj_pair (inj_merge inj_pair (inj_merge inj_side (inj_merge inj_side
    (inj_merge inj_pair (fun _ _ _ => Subsingleton.elim _ _)))))

def quote (z : Word) := pairWords z []
def order (x : List (Site m n)) := encodeList (x.map name)
def printCol (c : Column (Site m n)) := pairWords (rep c.digit) (order c.labels)
def rows (cs : Column.Table (Site m n)) := encodeList (cs.map printCol)

theorem app (x y : List Word) : encodeList (x ++ y) = encodeList x ++ encodeList y := by
  induction x with
  | nil => rfl
  | cons z x ih => simp [encodeList,ih,pairWords,List.append_assoc]

theorem cells (x : List Word) : encodeList x = x.flatMap quote := by
  induction x with
  | nil => rfl
  | cons z x ih => simp [encodeList,quote,ih,pairWords,List.append_assoc]

theorem cons (i : Site m n) (l : List (Site m n)) :
    order (i::l) = quote (name i) ++ order l := by
  simp [order,encodeList,quote,pairWords,List.append_assoc]

theorem rows_append (a b : Column.Table (Site m n)) :
    rows (a ++ b) = rows a ++ rows b := by simp [rows,app]

variable {D : Type} {w f : D → Word} {k : D → Nat}

theorem frame (h : Fast w f) : Fast w (fun x => quote (f x)) := h.pair (Fast.const [])

theorem run {u : Mark k → Word} (size : Len w k) (body : Fast (Search.Binary.Gen.more w k) u) :
    Fast w (fun x => encodeList ((List.finRange (k x)).map fun i => u ⟨x,i⟩)) := by
  apply Fast.change (loop size (frame body))
  intro x
  simp only [cells,List.flatMap_map]

theorem named {a : ∀ x, Logic.Pair (k x)}
    (p : Len w (fun x => (a x).1.val)) (b : Bit w (fun x => (a x).2)) :
    Fast w (fun x => pairName (a x)) := b.cat p

theorem namedAt {i : ∀ x, Fin (k x)} {b : D → Bool}
    (p : Len w (fun x => (i x).val)) (q : Bit w b) :
    Fast w (fun x => pairName (i x,b x)) := q.cat p

end Bloom.Compact.Emit
