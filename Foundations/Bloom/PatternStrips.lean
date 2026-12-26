import Bloom.PatternPrimal
namespace Bloom.Pattern
variable {n : Nat}

def side (s : Bool) : Face n := if s then W else label .C
def strip (s : Bool) (i : Fin n) : Triple n :=
  (side s,F i.val (Nat.le_of_lt i.isLt),panel i)

@[simp] theorem side_ne (s : Bool) (i : Nat) (p : i ≤ n) : side s ≠ F i p := by
  cases s
  · exact Ne.symm (F_ne_C i p)
  · exact Ne.symm (F_ne_W i p)

@[simp] theorem side_eq (s t : Bool) : side (n:=n) s = side t ↔ s = t := by
  cases s <;> cases t <;> simp [side,W,label]

theorem strip_touch {s : Bool} {i : Fin n} {y : Triple n}
    (e : CutEdge (strip s i) y) :
    ∃ j, ∃ p : j ≤ n, (j = i.val ∨ j = i.val+1) ∧
      free (side s) (F j p) = true ∧ hasPair y (side s) (F j p) = true := by
  have h := meet e
  have no : free (F i.val (Nat.le_of_lt i.isLt)) (panel i) = false := by
    simp [free,attaches,parent]
  simp only [meets,strip,pairTest,no,Bool.false_and,Bool.or_false,
    Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h | h
  · exact ⟨i.val, Nat.le_of_lt i.isLt,.inl rfl,h⟩
  · exact ⟨i.val+1, i.isLt,.inr rfl,h⟩

theorem strip_pair {s t : Bool} {i j : Fin n} (e : CutEdge (strip s i) (strip t j)) :
    s = t ∧ (i.val+1 = j.val ∨ j.val+1 = i.val) := by
  obtain ⟨m,p,b,_,h⟩ := strip_touch e
  have ne : s = t → i ≠ j := by rintro rfl rfl; exact e.2 rfl
  change hasPair (side t, F j.val (Nat.le_of_lt j.isLt),F (j.val+1) j.isLt) _ _ = true at h
  have q : F m p ≠ side t := Ne.symm (side_ne t m p)
  simp only [hasPair,decide_eq_true_eq,corners,List.mem_cons,List.not_mem_nil,
    side_eq,side_ne,F_eq,q] at h
  grind

private def stripFace : Face n → Bool
  | some (.inl .Q) | some (.inr _) => true
  | _ => false

private def checkAnchor (i : Fin 30) (x : Triple n) :=
  !(corners x).any stripFace ||
    ((!decide (label .C ∈ corners x) || i == 26 || i == 29) &&
     (!decide (W ∈ corners x) || i == 28 || i == 29))

set_option maxRecDepth 4000 in
private theorem checked (k : Nat) :
    (List.finRange 30).all (fun i => checkAnchor i (core (k+1) i)) = true := by rfl

theorem anchors (k : Nat) (u : Bool) (i : Fin 30) (j : Nat) (p : j ≤ k+1)
    (f : free (side u) (F j p) = true)
    (z : hasPair (core (k+1) i) (side u) (F j p) = true) :
    (u = false ∧ ((i = 26 ∧ j = 0) ∨ (i = 29 ∧ j = k+1))) ∨
    (u = true ∧ i = 28 ∧ j = 0) := by
  have h := List.all_eq_true.mp (checked k) i (List.mem_finRange _)
  simp only [hasPair,decide_eq_true_eq] at z
  have m := z.2
  have a : (corners (core (k+1) i)).any stripFace = true :=
    List.any_eq_true.mpr ⟨F j p,m,by cases j <;> rfl⟩
  change (! (corners (core (k+1) i)).any _ || _) = true at h
  rw [a,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  have not_C := F_ne_C j p
  have not_W := F_ne_W j p
  have not_I : F j p ≠ I := by cases j <;> simp [I,F,label,panel]
  have not_H : F j p ≠ H := by cases j <;> simp [H,F,label,panel]
  have q : F j p = label .Q ↔ j = 0 := F_eq (j:=0) (q:=by omega)
  have r : core (k+1) 29 = (label .C,W,F (k+1) (Nat.le_refl _)) := rfl
  cases u
  · have w : label .C ∈ corners (core (k+1) i) := z.1
    have b := h.1
    simp [w] at b
    rcases b with rfl | rfl
    · have g : core (k+1) 26 = (label .C,I,label .Q) := rfl
      simp [g,corners,not_C,not_I,q] at m
      exact .inl ⟨rfl,.inl ⟨rfl,m⟩⟩
    · simp [r,corners,not_C,not_W,F_eq] at m
      exact .inl ⟨rfl,.inr ⟨rfl,m⟩⟩
  · have w : W ∈ corners (core (k+1) i) := z.1
    have b := h.2
    simp [w] at b
    rcases b with rfl | rfl
    · have g : core (k+1) 28 = (H,W,label .Q) := rfl
      simp [g,corners,not_H,not_W,q] at m
      exact .inr ⟨rfl,rfl,m⟩
    · simp [r,corners,not_C,not_W,F_eq] at m
      subst j
      change free W (F (k+1) (Nat.le_refl _)) = true at f
      simp [free,attaches,parent] at f

theorem strip_fixed (k : Nat) (s : Bool) (i : Fin (k+1)) (j : Fin 30)
    (e : CutEdge (strip s i) (core (k+1) j)) :
    (s = false ∧ ((j = 26 ∧ i = 0) ∨ (j = 29 ∧ i.val = k))) ∨
    (s = true ∧ j = 28 ∧ i = 0) := by
  obtain ⟨m,p,b,f,h⟩ := strip_touch e
  have z := anchors k s j m p f h
  rcases z with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨rfl,.inl ⟨rfl,Fin.ext (by change i.val = 0; omega)⟩⟩
  · exact .inl ⟨rfl,.inr ⟨rfl,by omega⟩⟩
  · exact .inr ⟨rfl,rfl,Fin.ext (by change i.val = 0; omega)⟩

end Bloom.Pattern
