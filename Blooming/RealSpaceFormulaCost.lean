import Blooming.RealSpaceSturmCost

namespace Bloom.Search.RealSpace.Budget

def Light {n : Nat} (r : Packet n) (k : Nat) : Sentence → Prop
  | .pos a => Box r a k 16 512
  | .conj a b => Light r k a ∧ Light r k b
  | .neg a => Light r k a

def count : Sentence → Nat
  | .pos _ => 1
  | .conj a b => count a + count b
  | .neg a => count a

variable {n : Nat} {r : Packet n} {k l h : Nat} {a : Sentence} {f : Ask}

theorem first : Box r Code.Xcode k 16 512 := ⟨by decide,.X,_,Code.rep_X⟩
theorem final (hk : 1 ≤ k) : Box r (Code.Xcode.sub Code.one) k 16 512 :=
  ⟨by decide,(Coeff.X.sub (k:=0) Coeff.one).up hk,_,Code.rep_X.sub Code.rep_one⟩

theorem Light.clocked (h : Light r k a) (u : 1 ≤ k) : Light r k a.clocked :=
  ⟨⟨(first (r:=r) (k:=0)).neg.up u le_rfl,final u⟩,h⟩

theorem Light.factors (s : Light r k a) (oracle : Exact r h f) (u : k ≤ h) :
    factors f a = a.factors ∧ ∀ p ∈ a.factors, Box r p k 16 512 ∧ p.index ≠ none := by
  induction a with
  | pos x =>
    have v : Box r x k 16 512 := s
    rw [Budget.factors,Sentence.factors,v.index oracle u (by decide)]
    split
    · simp
    next e => simp [v,e]
  | neg a ih => exact ih s
  | conj a b l g =>
    obtain ⟨p,v⟩ := l s.1
    obtain ⟨q,w⟩ := g s.2
    rw [Budget.factors,Sentence.factors,p,q,List.forall_mem_append]
    exact ⟨rfl,v,w⟩

theorem Light.list (s : Light r k a) (oracle : Exact r h f) (u : k ≤ h) (e : 1 ≤ k) :
    list f a = a.list ∧ ∀ p ∈ a.list, Box r p k 16 512 ∧ p.index ≠ none := by
  obtain ⟨w,z⟩ := s.factors oracle u
  rw [Budget.list,Sentence.list,w]
  refine ⟨rfl,?_⟩
  rw [List.forall_mem_cons,List.forall_mem_cons]
  refine ⟨⟨first,mt Code.rep_X.zero.mp Polynomial.X_ne_zero⟩,
    ⟨final e,mt (Code.rep_X.sub Code.rep_one).zero.mp ?_⟩,z⟩
  simpa using Polynomial.X_sub_C_ne_zero (1:ℝ)

theorem Light.up (s : Light r k a) (e : k ≤ l) : Light r l a := by
  induction a with
  | pos => exact Box.up s e le_rfl
  | neg a ih => exact ih s
  | conj a b i j => exact ⟨i s.1,j s.2⟩

theorem all_cost {A : Type} (f : A → Sentence) (xs : List A)
    (ok : ∀ x ∈ xs, Light r k (f x) ∧ count (f x) ≤ l) :
    Light r k (Sentence.all (xs.map f)) ∧ count (Sentence.all (xs.map f)) ≤ 1+l*xs.length := by
  induction xs with
  | nil => exact ⟨⟨by decide,.one,_,Code.rep_one⟩,by simp [Sentence.all,count]⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨s,c⟩ := ih ok.2
    refine ⟨⟨ok.1.1,s⟩,?_⟩
    have := ok.1.2
    rw [List.map_cons,Sentence.all,count,List.length_cons,Nat.mul_succ]
    omega

theorem basic {p : P} (e : inputOK r p) : Box r p.code (inputHeight n) 16 512 :=
  ⟨e.1,e.2,_,p.rep⟩

theorem test_cost (m : Mode) (s : Pose n) (i : Fin n) {xs : List Test}
    (h : xs ∈ systems r m s i) (u : Test) (hu : u ∈ xs) :
    Light r (inputHeight n + 1) (Sentence.encode u) ∧ count (Sentence.encode u) ≤ 30 := by
  obtain ⟨d,p,w⟩ := input m s i h u hu
  have ok (e : Check × P) (he : e ∈ u.gate) :
      Light r (inputHeight n + 1) (Sentence.check e.1 e.2.code) ∧
      count (Sentence.check e.1 e.2.code) ≤ 2 := by
    have v := basic (w e he)
    have b := v.up (Nat.le_succ _) le_rfl
    cases t : e.1
    · exact ⟨⟨b,v.neg⟩,le_rfl⟩
    · exact ⟨b,Nat.le_succ 1⟩
    exact ⟨v.neg,Nat.le_succ 1⟩
  obtain ⟨g,l⟩ := all_cost _ _ ok
  have b : Light r (inputHeight n + 1) (Sentence.body u) ∧ count (Sentence.body u) ≤ 1 := by
    have v := basic p
    unfold Sentence.body
    split
    · exact ⟨v.up (Nat.le_succ _) le_rfl,le_rfl⟩
    exact ⟨v.neg,le_rfl⟩
  refine ⟨⟨g,b.1⟩,?_⟩
  have := b.2
  simp only [Sentence.encode,count]
  omega

def rows (n : Nat) := width (width (width (2*n+5)))

theorem clause_cost (m : Mode) (s : Pose n) (i : Fin n) {xs : List Test}
    (h : xs ∈ systems r m s i) :
    Light r (inputHeight n+1) (Sentence.combine xs) ∧
    count (Sentence.combine xs) ≤ 1+30*rows n := by
  obtain ⟨u,d⟩ := all_cost Sentence.encode xs (test_cost m s i h)
  exact ⟨u,d.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((bounds r m s i).2 xs h).1) _)⟩

end Bloom.Search.RealSpace.Budget
