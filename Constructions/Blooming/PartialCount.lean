import Blooming.PartialRoute
import Blooming.PartialImports

namespace Bloom.Spatial.Solid
noncomputable section
variable {n : Nat} {d : Solid n} {s t : Setting n}
variable {j : Fin n} {u : Time} {k : Nat}

def charge (j i : Fin n) (v : Time) : Nat :=
  (if v = time.finish then 1 else 0) + (if i = j ∧ v ≠ time.start then 1 else 0)

def progress (j : Fin n) (s : Setting n) := ∑ i : Fin n, charge j i (s i)

theorem start_ne_finish : time.start ≠ time.finish :=
  fun h => zero_ne_one (α:=ℝ) (congrArg Subtype.val h)

theorem credit {i : Fin n} (hu : 0 < u.val ∧ u.val < 1) (change : SingleChange s t i)
    (piece : Piece j u s t i) : progress j t = progress j s + 1 := by
  have u0 : u ≠ time.start := fun e => ne_of_gt hu.1 (congrArg Subtype.val e)
  have u1 : u ≠ time.finish := fun e => ne_of_lt hu.2 (congrArg Subtype.val e)
  have delta : charge j i (t i) = charge j i (s i) + 1 := by
    unfold Piece at piece
    split at piece
    · rename_i he
      subst i
      rcases piece with ⟨x,y⟩|⟨x,y⟩ <;>
        simp [charge,x,y,start_ne_finish,start_ne_finish.symm,u0,u1]
    · rename_i he
      simp [charge,piece.1,piece.2,he,start_ne_finish]
  have point (l : Fin n) : charge j l (t l) =
      charge j l (s l) + (if l = i then 1 else 0) := by
    by_cases e : l = i
    · subst l;simpa using delta
    · simp [e,change.2 l e]
  unfold progress
  simp_rw [point]
  rw [Finset.sum_add_distrib]
  simp

theorem Paused.length (hu : 0 < u.val ∧ u.val < 1) (h : d.Paused j u s t k) :
    progress j t = progress j s + k := by
  induction h with
  | done => simp
  | move e piece _ ih =>
    rw [ih,credit hu e.1 piece]
    omega

theorem one_pause (hu : 0 < u.val ∧ u.val < 1)
    (h : d.Paused j u (time.rest (folded n)) (time.rest (flat n)) k) :
    d.Net ∧ k = n+1 := by
  have eq := h.length hu
  have a : progress j (time.rest (folded n)) = 0 := by
    simp [progress,charge,Clock.rest,folded,start_ne_finish]
  have b : progress j (time.rest (flat n)) = n+1 := by
    simp [progress,charge,Clock.rest,flat,start_ne_finish.symm,Finset.sum_add_distrib]
  rw [a,b] at eq
  exact ⟨h.net,by omega⟩

end
end Bloom.Spatial.Solid
