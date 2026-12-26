import Blooming.SearchSyntax
import Blooming.SearchBinary

namespace Bloom.Search.Binary.Gen
variable {A : Type} {w : A → Word} {n : A → Nat}
   {f g : ∀ x, Face (n x)} {i j : ∀ x, Fin (n x)}

theorem Idx.zero (w : A → Word) (n : A → Nat) :
    Idx w (fun x => (0 : Face (n x))) := Len.const 0
theorem Idx.succ (a : Idx w i) : Idx w (fun x => (i x).succ) :=
  Len.add a (Len.const 1)
theorem Idx.normal (a : Idx w f) : V3 w (fun x => Search.normal (f x)) := by
  have k (c : Fin 3) : E w (n:=n) (fun x => .param (.inl (f x,c))) :=
    (Fast.const (unary 2)).cat (((Len.times 7 a).add (Len.const c.val)).code)
  exact ⟨k 0,k 1,k 2⟩
theorem Idx.pin (a : Idx w i) : V3 w (fun x => Search.pin (i x)) := by
  have k (c : Fin 3) : E w (n:=n) (fun x => .param (.inr (.inr (i x,c)))) :=
    (Fast.const (unary 2)).cat ((((Len.times 7 a).add (Len.const 4)).add (Len.const c.val)).code)
  exact ⟨k 0,k 1,k 2⟩
theorem Idx.localPt (a : Idx w f) (b l : Bool) :
    V3 w (fun x => Search.localPt b l (f x)) := by
  have k (c : Fin 3) : E w (n:=n) (fun x => .var (.inr (.inr (b,l,f x,c)))) :=
    (Fast.const (unary 3)).cat (((((Len.const 2).add (Len.times 13 a)).add
      (Len.const (6*b.toNat))).add (Len.const (3*l.toNat))).add (Len.const c.val)).code
  exact ⟨k 0,k 1,k 2⟩
theorem Idx.factor (a : Idx w f) : E w (fun x => Search.factor (f x)) :=
  (Fast.const (unary 3)).cat ((Len.const 1).add (Len.times 13 a)).code
theorem Idx.offset (a : Idx w f) : E w (fun x => Search.offset (f x)) :=
  (Fast.const (unary 2)).cat ((Len.times 7 a).add (Len.const 3)).code
theorem Idx.form (a : Idx w f) : V3 w (fun x => unitForm (f x)) :=
  V3.scale a.factor a.normal
theorem Idx.off (a : Idx w f) : E w (fun x => unitOffset (f x)) :=
  a.factor.mul a.offset

theorem Idx.norm (a : Idx w f) : B w (fun x => normalize (f x)) :=
  B.cons .lt (E.zero _ _) a.factor (B.single .eq (a.form.inner a.form) (E.one _ _))

theorem band (w : A → Word) (n : A → Nat) : B w (fun x => interval (n x)) :=
  B.cons .le (E.zero _ _) (E.clock _ _) (B.single .le (E.clock _ _) (E.one _ _))

theorem Idx.wall (a : Idx w f) (d : Idx w g) (m : Mode) (l : Bool) :
    B w (fun x => support m l (f x) (g x)) := by
  have s (k : Cmp) := B.single k (d.form.inner (a.localPt true l)) d.off
  cases m with
  | strict => exact s .le
  | weak =>
    apply Fast.change ((d.eq a).branch (s .le) (s .lt))
    intro x
    by_cases e : g x = f x <;> simp [support,e]

theorem Idx.skin (a : Idx w f) (z : Len w n) (m : Mode) (l : Bool) :
    B w (fun x => material m l (f x)) := by
  unfold material
  refine B.append (B.append ((a.localPt false l).equal (a.localPt true l))
    (B.single .eq (a.form.inner (a.localPt true l)) a.off)) ?_
  apply B.every (z.add (Len.const 1))
  exact Idx.wall (A:=Mark (fun x => n x+1)) (n:=fun x => n x.1) (f:=fun x => f x.1) (g:=fun x => x.2)
    (a.lift _) (idx _ _) m l

theorem Idx.sep (a : Idx w f) (d : Idx w g) (m : Mode) :
    B w (fun x => separate m (f x) (g x)) := by
  cases m with
  | strict =>
    have r := Idx.zero w n
    have v := (r.localPt false false).minus (r.localPt false true)
    exact B.single .lt (E.zero _ _) (v.inner v)
  | weak =>
    simpa [separate] using B.single .lt (E.zero w n) (E.ite (a.eq d) (E.zero w n) (E.one w n))

theorem Idx.read (a : Idx w f) (d : Idx w g) (z : Len w n) (m : Mode) :
    B w (fun x => reading m (f x) (g x)) :=
  let r := Idx.zero w n
  (((a.skin z m false).append (d.skin z m true)).append (a.sep d m)).append
    ((r.localPt true false).equal (r.localPt true true))

end Bloom.Search.Binary.Gen
