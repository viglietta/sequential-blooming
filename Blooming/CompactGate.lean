import Blooming.CompactLabels

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Complexity ConvexUnfolding
open SectionI.Reg (rep)
open Logic (Pair)
open Digits (Column)

variable {D : Type} {w : D → Word} {m n : D → Nat}
abbrev Label (w : D → Word) {m n : D → Nat} (s : ∀ x, Site (m x) (n x)) :=
  Fast w (fun x => name (s x))
abbrev Labels (w : D → Word) {m n : D → Nat} (s : ∀ x, List (Site (m x) (n x))) :=
  Fast w (fun x => order (s x))
abbrev Printed (w : D → Word) {m n : D → Nat} (s : ∀ x, Column (Site (m x) (n x))) :=
  Fast w (fun x => printCol (s x))

theorem Label.one {s : ∀ x, Site (m x) (n x)} (h : Label w s) :
    Labels w (fun x => [s x]) := frame h
theorem Label.pre {s : ∀ x, Site (m x) (n x)} {t : ∀ x, List (Site (m x) (n x))}
    (h : Label w s) (g : Labels w t) : Labels w (fun x => s x :: t x) :=
  (frame h |>.cat g).change fun _ => (cons _ _).symm
theorem Labels.mk {t : ∀ x, List (Site (m x) (n x))}
    (g : Labels w t) (d : Nat) : Printed w (fun x => ⟨t x,d⟩) :=
  (Fast.const (rep d)).pair g

structure Half (D : Type) (m n : D → Nat) where
  p : ∀ x, Pair (m x+2) → Site (m x) (n x)
  s : ∀ x, Side (m x) (n x) → Site (m x) (n x)
  P : Word
  S : Word
  input : ∀ x i, name (p x i) = P ++ pairName i
  aux : ∀ x i, name (s x i) = S ++ sideName i

def Half.lift {E : Type} (u : Half D m n) (a : E → D) :
    Half E (fun x => m (a x)) (fun x => n (a x)) :=
  ⟨fun x => u.p (a x),fun x => u.s (a x),u.P,u.S,
    fun x => u.input (a x),fun x => u.aux (a x)⟩

variable (u : Half D m n)

theorem Half.bit {i : ∀ x, Fin (m x+2)} {b : D → Bool}
    (k : Len w (fun x => (i x).val)) (l : Bit w b) :
    Label w (fun x => u.p x (i x,b x)) :=
  ((Fast.const u.P).cat (l.cat k)).change fun x => (u.input x (i x,b x)).symm
theorem Half.pin {a : ∀ x, Pair (m x)} (k : Port w a) :
    Label w (fun x => port (u.p x) (a x)) :=
  u.bit (i:=fun x => pos (a x).1) (k.index.add (Len.const 2)) k.sign
theorem Half.slack {j : ∀ x, Fin (n x)} (k : Len w (fun x => (j x).val)) (b : Bool) :
    Label w (fun x => u.s x (.inl (j x,b))) := by
  apply Fast.change ((Fast.const u.S).cat ((Fast.const [false,b]).cat k))
  intro x
  rw [u.aux]
  rfl

theorem Half.gate {j : ∀ x, Fin (n x)} {a : ∀ x, Latch.Signed (m x)}
    (k : Len w (fun x => (j x).val)) (t : Row w a) :
    Printed w (fun x => gateCol (u.p x) (u.s x) (j x) (a x)) := by
  have tail := (u.slack (j:=j) k false).pre (u.slack (j:=j) k true).one
  have mid := (u.pin t.gate2).pre ((u.pin t.gate3).pre tail)
  have row := (u.pin t.gate1).pre mid
  have heavy := (u.pin t.gate1).pre row
  apply Fast.change (t.tag.branch (heavy.mk 4) (row.mk 3))
  intro x
  dsimp only
  cases a x <;> rfl

theorem Half.pair {i : ∀ x, Fin (m x+2)} (k : Len w (fun x => (i x).val)) :
    Printed w (fun x => pairCol (u.p x) (i x)) :=
  ((u.bit (i:=i) k (Bit.const true)).pre (u.bit (i:=i) k (Bit.const false)).one).mk 1

theorem Half.tagged : Printed w (fun x => tagCol (u.p x) (u.s x)) := by
  have h : Label w (fun x => u.s x (.inr (.inr ()))) :=
    (Fast.const (u.S ++ [true,true])).change fun x => (u.aux x (.inr (.inr ()))).symm
  have a := u.bit (i:=fun x => Compact.first (m x)) (Len.const 0) (Bit.const (w:=w) true)
  have b := u.bit (i:=fun x => second (m x)) (Len.const 1) (Bit.const (w:=w) true)
  exact (a.pre (b.pre h.one)).mk 1

theorem Half.endpoint {j : ∀ x, Fin (m x)} {a : ∀ x, Logic.Word (m x)}
    (k : Len w (fun x => (j x).val)) (h : Fast w (fun x => List.ofFn (a x))) (d : Bool) :
    Printed w (fun x => pinCol (u.p x) (u.s x) d (a x) (j x)) := by
  have s : Label w (fun x => u.s x (.inr (.inl (j x,d)))) := by
    apply Fast.change ((Fast.const u.S).cat ((Fast.const [true,false,d]).cat k))
    intro x
    rw [u.aux]
    rfl
  have r := flip (get_bit (x:=a) (j:=j) h k)
  have b := u.bit (i:=fun x => pos (j x)) (k.add (Len.const 2)) r
  have t : Len w (fun x => (tag (m x) d).val) := by
    cases d
    · exact Len.const 0
    exact Len.const 1
  exact ((u.bit (i:=fun x => tag (m x) d) t (Bit.const true)).pre (b.pre s.one)).mk 1

end Bloom.Compact.Emit
