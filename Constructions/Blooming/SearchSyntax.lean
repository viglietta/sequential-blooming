import Blooming.SearchMap

namespace Bloom.Search.Binary.Gen

variable {A : Type} {w : A → Word} {n m : A → Nat}
   {p q : ∀ x, Term (n x)} {u v : ∀ x, Triple (n x)}
   {b c : ∀ x, Block (n x)} {f g : ∀ x, Fin (m x)}

abbrev Idx (w : A → Word) {m : A → Nat} (f : ∀ x, Fin (m x)) :=
   Len w (fun x => (f x).val)
abbrev E (w : A → Word) {n : A → Nat} (p : ∀ x, Term (n x)) :=
   Fast w (fun x => term (p x))
abbrev B (w : A → Word) {n : A → Nat} (b : ∀ x, Block (n x)) :=
   Fast w (fun x => block (b x))
structure V3 (w : A → Word) {n : A → Nat} (u : ∀ x, Triple (n x)) : Prop where
   fst : E w (fun x => (u x).1)
   snd : E w (fun x => (u x).2.1)
   trd : E w (fun x => (u x).2.2)

theorem Idx.eq (a : Idx w f) (b : Idx w g) :
    Bit w (fun x => decide (f x = g x)) := by
  apply Fast.change (Fast.eq a b)
  intro x
  simp only [List.cons.injEq, and_true, decide_eq_decide]
  exact ⟨fun h => Fin.ext (by simpa [ConvexUnfolding.SectionI.Reg.rep] using congrArg List.length h), fun h => by simp [h]⟩

theorem E.zero (w : A → Word) (n : A → Nat) :
    E w (n:=n) (fun _ => .zero) := Fast.const (unary 0)
theorem E.one (w : A → Word) (n : A → Nat) :
    E w (n:=n) (fun _ => .one) := Fast.const (unary 1)
theorem E.clock (w : A → Word) (n : A → Nat) :
    E w (fun x => Search.clock (n x)) := Fast.const (unary 3 ++ unary 0)
theorem E.add (a : E w p) (b : E w q) :
    E w (fun x => .add (p x) (q x)) := ((Fast.const (unary 4)).cat a).cat b
theorem E.sub (a : E w p) (b : E w q) :
    E w (fun x => .sub (p x) (q x)) := ((Fast.const (unary 5)).cat a).cat b
theorem E.mul (a : E w p) (b : E w q) :
    E w (fun x => .mul (p x) (q x)) := ((Fast.const (unary 6)).cat a).cat b

theorem E.ite {t : A → Bool} (h : Bit w t) (a : E w p) (b : E w q) :
    E w (fun x => if t x then p x else q x) :=
  (h.branch a b).change fun x => by cases e : t x <;> simp [e]

theorem V3.plus (a : V3 w u) (b : V3 w v) :
    V3 w (fun x => Search.plus (u x) (v x)) :=
  ⟨a.fst.add b.fst,a.snd.add b.snd,a.trd.add b.trd⟩
theorem V3.minus (a : V3 w u) (b : V3 w v) :
    V3 w (fun x => Search.minus (u x) (v x)) :=
  ⟨a.fst.sub b.fst,a.snd.sub b.snd,a.trd.sub b.trd⟩
theorem V3.scale (a : E w p) (b : V3 w u) :
    V3 w (fun x => Search.scale (p x) (u x)) :=
  ⟨a.mul b.fst,a.mul b.snd,a.mul b.trd⟩
theorem V3.inner (a : V3 w u) (b : V3 w v) :
    E w (fun x => Search.inner (u x) (v x)) :=
  ((a.fst.mul b.fst).add (a.snd.mul b.snd)).add (a.trd.mul b.trd)
theorem V3.wedge (a : V3 w u) (b : V3 w v) :
    V3 w (fun x => Search.wedge (u x) (v x)) :=
  ⟨(a.snd.mul b.trd).sub (a.trd.mul b.snd),
   (a.trd.mul b.fst).sub (a.fst.mul b.trd),
   (a.fst.mul b.snd).sub (a.snd.mul b.fst)⟩

theorem B.nil (w : A → Word) (n : A → Nat) : B w (n:=n) (fun _ => []) := Fast.const []
theorem B.cons (k : Cmp) (a : E w p) (d : E w q) (e : B w b) :
    B w (fun x => ⟨k,p x,q x⟩ :: b x) :=
  (Fast.const (unary (tag k))).cat (a.cat (d.cat e))
theorem B.single (k : Cmp) (a : E w p) (d : E w q) :
    B w (n:=n) (fun x => [⟨k,p x,q x⟩]) := B.cons k a d (B.nil w n)
theorem V3.equal (a : V3 w u) (b : V3 w v) :
    B w (fun x => Search.equal (u x) (v x)) :=
  B.cons .eq a.fst b.fst (B.cons .eq a.snd b.snd (B.single .eq a.trd b.trd))

theorem block_add {n : Nat} (a b : Block n) : block (a ++ b) = block a ++ block b := by
  induction a with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,block,ih,List.append_assoc]
theorem B.append (a : B w b) (d : B w c) : B w (fun x => b x ++ c x) :=
  (a.cat d).change fun _ => (block_add _ _).symm

theorem B.every {u : ∀ x, Fin (m x) → Block (n x)} (a : Len w m)
    (b : B (more w m) (fun x => u x.1 x.2)) :
    B w (fun x => Search.every (u x)) := by
  apply Fast.change (loop a b)
  intro x
  simp only [Search.every]
  induction List.finRange (m x) with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons,List.flatMap_cons,block_add,ih]

end Bloom.Search.Binary.Gen
