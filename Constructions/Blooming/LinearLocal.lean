import Blooming.LinearTrace

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

variable {A : Type} {t : Test m A} {b c : State m A}

abbrev Steps (t : Test m A) := Trace (Edit t) toll

theorem reverseRun {j k : Nat} (p : Steps t b c j k) : Steps t c b j k := by
  induction p with
  | stay => exact .stay _
  | @step a d e i l h _ ih =>
    have back : Edit t d a := ⟨h.2.1,h.1,h.2.2.symm⟩
    rw [Nat.add_comm 1 i,Nat.add_comm (toll ..) l,show toll a d = toll d a by simp [toll,eq_comm]]
    exact ih.trans (.single back)

private theorem one (hb : Ordinary t b) (hc : Ordinary t c) (_same : b.z = c.z)
    (d : Change b c) : Steps t b c 1 0 := by
  simpa [toll,_same] using Trace.single (fee:=toll) (show Edit t b c from ⟨hb,hc,d⟩)

private def middleState (z : Bool) (x y : Word m) (a : A → Bool) (i : Fin m) : State m A :=
  let r := fun p : Pair m => if p.1 = i then z else encode y p
  if z then ⟨r,encode x,a,z⟩ else ⟨encode x,r,a,z⟩

private theorem valid_middle (h : Bounds t) (z : Bool) (x y : Word m) (a : A → Bool) (i : Fin m) :
    Ordinary t (middleState z x y a i) := by
  cases z <;> simp only [ordinary_iff h,Row,middleState,Bool.false_eq_true,ite_false,ite_true,intermediate,imb_encode] <;> exact .inr ⟨by first | rfl | trivial,by first | rfl | trivial⟩

private theorem swap_aux {x y : Word m} {z : Bool} {a a' : A → Bool}
    (h : Ordinary t (put z x y a)) (q : Ordinary t (put z x y a')) (e : Flip a a') :
    Steps t (put z x y a) (put z x y a') 1 0 := by
  cases z <;> exact one h q rfl (.inr (.inr (.inl ⟨rfl,rfl,rfl,e⟩)))

private theorem half {y : Word m} (z : Bool) (i : Fin m) :
    Flip (encode y) (fun p : Pair m => if p.1 = i then z else encode y p) := by
  refine ⟨(i, if z then !(y i) else y i),?_,?_⟩
  · cases z <;> cases e : y i <;> simp [encode,e]
  · rintro ⟨j,a⟩ ne
    by_cases eq : j = i
    · subst j
      cases z <;> cases e : y i <;> cases a <;> simp [encode,e] at ne ⊢
    · simp [eq]

private theorem rise (ok : Bounds t) {z : Bool} {x y : Word m} {a : A → Bool}
    (h : Ordinary t (put z x y a)) (i : Fin m) :
    Steps t (put z x y a) (middleState z x y a i) 1 0 := by
  have q := valid_middle ok z x y a i
  cases z
  · exact one h q rfl (.inr (.inl ⟨rfl,rfl,rfl,half _ _⟩))
  · exact one h q rfl (.inl ⟨rfl,rfl,rfl,half _ _⟩)

private theorem swap_pair (ok : Bounds t) {z : Bool} {x y y' : Word m} {a : A → Bool}
    (h : Ordinary t (put z x y a)) (q : Ordinary t (put z x y' a)) (e : Flip y y') :
    Steps t (put z x y a) (put z x y' a) 2 0 := by
  obtain ⟨i,_,rest⟩ := e
  have same : (fun p : Pair m => if p.1 = i then z else encode y p) =
      (fun p : Pair m => if p.1 = i then z else encode y' p) := by
    funext p
    by_cases d : p.1 = i
    · simp [d]
    · simp [d,encode,rest _ d]
  have k := rise ok h i
  rw [middleState,same] at k
  exact k.trans (reverseRun (rise ok q i))

private theorem better_sum {I : Type} (z : Bool) (xs : List I) (u v : I → Nat)
    (h : ∀ i, toward z (u i) (v i)) : toward z (xs.map u).sum (xs.map v).sum := by
  cases z <;> simp [toward] at h ⊢ <;> induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (h i) ih

private theorem toward_aux (t : Test m A) (z : Bool) (u v : A → Bool)
    (best : ∀ i, u i = v i ∨ v i = z) :
    toward z (sumBits t.as (fun i => t.weight (.inr (.inr i))) u)
      (sumBits t.as (fun i => t.weight (.inr (.inr i))) v) := by
  apply better_sum
  intro i
  rcases best i with h|h
  · rw [h]; simp [toward]
  · rw [h]
    cases z <;> cases u i <;> simp [toward]

theorem toward_common (h : Bounds t) {z : Bool} {x y : Word m} {u v : A → Bool}
    (p : Ordinary t (put z x y u)) (goal : ∀ i, u i = v i ∨ v i = z) :
    Steps t (put z x y u) (put z x y v) (diff t.as u v) 0 ∧ Ordinary t (put z x y v) := by
  classical
  suffices ∀ l : List A, l.Nodup → (∀ i, i ∉ l → u i = v i) →
      Steps t (put z x y u) (put z x y v) (diff l u v) 0 ∧ Ordinary t (put z x y v)
    from this t.as t.nd (fun i n => (n (t.allAux i)).elim)
  intro l
  induction l generalizing u with
  | nil =>
    intro _ eq
    have e : u = v := funext fun i => eq i (by simp)
    subst u
    exact ⟨.stay _,p⟩
  | cons i l ih =>
    intro nd same
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    by_cases e : u i = v i
    · rw [diff_cons,ite_eq_left e,Nat.zero_add]
      exact ih p goal nd (fun j hj => by
        by_cases d : j = i
        · subst j;exact e
        · exact same j (by simp [d,hj]))
    let w := fun j => if j = i then v i else u j
    have eq : ∀ j, u j = w j ∨ w j = z := by
      intro j
      by_cases d : j = i
      · subst j;simpa only [w,ite_true] using goal i
      · exact .inl (by simp [w,d])
    have valid : Ordinary t (put z x y w) := by
      rw [valid_put h] at p ⊢
      have q := toward_aux t z u w eq
      cases z <;> simp [put,toward,ell] at p q ⊢ <;> omega
    have flip : Flip u w := ⟨i,by simp [w,e],fun j d => by simp [w,d]⟩
    have gw : ∀ j, w j = v j ∨ v j = z := by
      intro j
      by_cases d : j = i
      · simp [w,d]
      · simpa [w,d] using goal j
    obtain ⟨after,last⟩ := ih valid gw nd (fun j hj => by
      by_cases d : j = i
      · simp [w,d]
      · simpa [w,d] using same j (by simp [d,hj]))
    have ew : diff l u v = diff l w v := local_eq l (fun j hj => by
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [w,ne])
    rw [diff_cons,ite_eq_right e,ew]
    exact ⟨(swap_aux p valid flip).trans after,last⟩

theorem local_step (h : Bounds t) {z : Bool} {x y y' : Word m} {u v : A → Bool}
    (p : Ordinary t (put z x y u)) (q : Ordinary t (put z x y' v)) (e : Flip y y') :
    Steps t (put z x y u) (put z x y' v) (diff t.as u v+2) 0 := by
  obtain ⟨before,pu⟩ := toward_common (v:=common z u v) h p (fun i => by unfold common; split <;> simp)
  obtain ⟨after,pv⟩ := toward_common (v:=common z u v) h q (fun i => by
    unfold common; split
    · rename_i e;exact .inl e.symm
    · exact .inr rfl)
  rw [←diff_split z,show diff t.as u (common z u v) + diff t.as v (common z u v) + 2 =
    diff t.as u (common z u v) + 2 + diff t.as v (common z u v) by omega]
  exact (before.trans (swap_pair h pu pv e)).trans (reverseRun after)

end Bloom.Compact.Linear
