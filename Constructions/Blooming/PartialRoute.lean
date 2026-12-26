import Blooming.Partial

namespace Bloom.Spatial.Solid
noncomputable section
variable {n : Nat} {d : Solid n} {s t : Setting n}

def put (s : Setting n) (i : Fin n) (u : Time) : Setting n :=
  fun j => if j = i then u else s j

def OrderedAlong (u v a b : Time) : Prop :=
  (u.val ≤ a.val ∧ a.val ≤ b.val ∧ b.val ≤ v.val) ∨
  (v.val ≤ b.val ∧ b.val ≤ a.val ∧ a.val ≤ u.val)

def Subturn (d : Solid n) (s t : Setting n) (i : Fin n) : Prop :=
  SingleChange s t i ∧ ∀ a b, OrderedAlong (s i) (t i) a b →
    ∀ p q, d.motion.Touch (put s i b) p q → d.motion.Touch (put s i a) p q

def PartialStep (d : Solid n) (s t : Setting n) := ∃ i, d.Subturn s t i

theorem Subturn.ends {i : Fin n} (h : d.Subturn s t i) : d.EndStep s t := by
  have lo : put s i (s i) = s := by
    funext j
    by_cases hj : j = i
    · subst j; simp [put]
    · simp [put,hj]
  have hi : put s i (t i) = t := by
    funext j
    by_cases hj : j = i
    · subst j; simp [put]
    · simp [put,hj,h.1.2 j hj]
  have ord : OrderedAlong (s i) (t i) (s i) (t i) := by
    rcases le_total (s i).val (t i).val with le|le
    · exact .inl ⟨le_refl _,le,le_refl _⟩
    · exact .inr ⟨le_refl _,le,le_refl _⟩
  have p := h.2 _ _ ord
  rw [lo,hi] at p
  exact ⟨⟨i,h.1⟩,p⟩

def PartialOpening (d : Solid n) :=
  Walk d.PartialStep (time.rest (folded n)) (time.rest (flat n))

theorem net_of_partial (path : d.PartialOpening) : d.Net :=
  net_of_endsteps (liftWalk (fun _ _ e => e.elim fun _ h => h.ends) path)

def Piece (j : Fin n) (u : Time) (s t : Setting n) (i : Fin n) :=
  if i = j then
    (s i = time.start ∧ t i = u) ∨ (s i = u ∧ t i = time.finish)
  else s i = time.start ∧ t i = time.finish

inductive Paused (d : Solid n) (j : Fin n) (u : Time) :
    Setting n → Setting n → Nat → Prop
  | done (s : Setting n) : Paused d j u s s 0
  | move {s t v i k} (h : d.Subturn s t i) (a : Piece j u s t i)
      (tail : Paused d j u t v k) : Paused d j u s v (k+1)

variable {j : Fin n} {u : Time} {k : Nat}

theorem Paused.path (h : d.Paused j u s t k) : Walk d.PartialStep s t := by
  induction h with
  | done => exact .stay _
  | move e _ _ ih => exact .step ⟨_,e⟩ ih

theorem Paused.monotone (h : d.Paused j u s t k) (i : Fin n) : (s i).val ≤ (t i).val := by
  induction h with
  | done => exact le_refl _
  | @move a b c l k e piece _ ih =>
    apply le_trans _ ih
    by_cases h : i = l
    · subst l
      unfold Piece at piece
      split at piece
      · rcases piece with ⟨x,y⟩|⟨x,y⟩
        · rw [x,y]; exact u.property.1
        · rw [x,y]; exact u.property.2
      · rw [piece.1,piece.2]; exact zero_le_one
    · rw [e.1.2 i h]

theorem Paused.net (h : d.Paused j u (time.rest (folded n)) (time.rest (flat n)) k) : d.Net :=
  net_of_partial h.path

end
end Bloom.Spatial.Solid
