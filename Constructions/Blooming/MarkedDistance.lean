import Blooming.Reduction
import Blooming.CompactGraph
import Bloom.LongSpectrum

namespace Bloom.Compact
open SingleCut.Marked (valid)
open Logic (Word)
variable {m : Nat} (G : Net m) (a b : Word m)
abbrev reversal := SingleCut.Flip (valid G)
def tags (x : Node m) := (!x (first m)).toNat + (x (second m)).toNat

theorem cost {x y : Node m} (e : adjacent G a b x y) :
    (raw x = raw y ∧ tags y ≤ tags x + 1) ∨
    (reversal G (raw x) (raw y) ∧ tags y = tags x) := by
  obtain ⟨vx,vy,c⟩ := e
  rcases c with rfl|⟨i,ne,same⟩
  · exact .inl ⟨rfl,by omega⟩
  cases i using Fin.cases with
  | zero =>
    have eq : x (second m) = y (second m) := same _ (by simp [second])
    refine .inl ⟨funext fun k => same (pos k) (Fin.succ_ne_zero _),?_⟩
    unfold tags
    rw [eq]
    cases x (first m) <;> cases y (first m) <;> simp <;> omega
  | succ i =>
    have eq : x (first m) = y (first m) := same _ (Ne.symm (Fin.succ_ne_zero _))
    cases i using Fin.cases with
    | zero =>
      refine .inl ⟨funext fun k => same (pos k) (fun e => Fin.succ_ne_zero _ (Fin.succ_inj.mp e)),?_⟩
      unfold tags
      rw [eq]
      cases x (second m) <;> cases y (second m) <;> simp <;> omega
    | succ k =>
      refine .inr ⟨⟨vx.1,vy.1,k,ne,fun l h => same (pos l) (by simp [pos,h])⟩,?_⟩
      unfold tags
      rw [eq,same (second m) (fun e => Fin.succ_ne_zero _ (Fin.succ_inj.mp e.symm))]

theorem extract {k : Nat} (path : Count (adjacent G a b) (fun _ _ => 1) (start a) (stop b) k) :
    ∃ d, Count (reversal G) (fun _ _ => 1) a b d ∧ d+2 ≤ k := by
  have rule {x y : Node m} {n}
      (p : Count (adjacent G a b) (fun _ _ => 1) x y n) :
      ∃ d, Count (reversal G) (fun _ _ => 1) (raw x) (raw y) d ∧
        d + tags y ≤ n + tags x := by
    induction p with
    | stay => exact ⟨0,.stay _,by omega⟩
    | step e _ ih =>
      obtain ⟨d,r,h⟩ := ih
      rcases cost G a b e with ⟨v,w⟩|⟨v,w⟩
      · exact ⟨d,by rw [v];exact r,by omega⟩
      exact ⟨1+d,.step v r,by omega⟩
  simpa [tags,start,stop] using rule path

theorem lift_step {x y : Word m} (e : reversal G x y) :
    adjacent G a b (plain x) (plain y) := by
  obtain ⟨vx,vy,i,ne,rest⟩ := e
  refine ⟨(valid_plain ..).mpr vx,(valid_plain ..).mpr vy,.inr ⟨pos i,ne,?_⟩⟩
  intro j h
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact rest k (by simpa [pos] using h)

theorem enter (ha : valid G a) (hb : valid G b) {d}
    (p : Count (reversal G) (fun _ _ => 1) a b d) :
    Count (adjacent G a b) (fun _ _ => 1) (start a) (stop b) (d+2) := by
  have go {x y : Word m} {k} (c : Count (reversal G) (fun _ _ => 1) x y k) :
      Count (adjacent G a b) (fun _ _ => 1) (plain x) (plain y) k := by
    induction c with
    | stay => exact .stay _
    | step e _ ih => exact .step (lift_step G a b e) ih
  have inS : adjacent G a b (start a) (plain a) := by
    refine ⟨valid_start G a b ha,(valid_plain ..).mpr ha,.inr ⟨first m,by simp [start,plain],?_⟩⟩
    intro j h
    cases j using Fin.cases with
    | zero => exact False.elim (h rfl)
    | succ => rfl
  have outT : adjacent G a b (plain b) (stop b) := by
    refine ⟨(valid_plain ..).mpr hb,valid_stop G a b hb,.inr ⟨second m,by simp [stop,plain],?_⟩⟩
    intro j h
    cases j using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => exact False.elim (h rfl)
      | succ => rfl
  rw [show d+2 = 1+(d+1) by omega]
  exact .step inS ((go p).trans (.single outT))

theorem distance (ha : valid G a) (hb : valid G b) (k : Nat) :
    Count (adjacent G a b) (fun _ _ => 1) (start a) (stop b) k ↔
    ∃ d, Count (reversal G) (fun _ _ => 1) a b d ∧ d+2 ≤ k := by
  refine ⟨extract G a b,?_⟩
  rintro ⟨d,p,h⟩
  have pad (n : Nat) : Count (adjacent G a b) (fun _ _ => 1) (stop b) (stop b) n := by
    induction n with
    | zero => exact .stay _
    | succ n ih => rw [Nat.add_comm];exact .step (graph G a b ha hb).finish ih
  have r := (enter G a b ha hb p).trans (pad (k-(d+2)))
  rwa [Nat.add_sub_of_le h] at r

theorem spectrum (ha : valid G a) (hb : valid G b) (k : Nat) :
    Logic.FeasibleCount (test G a b) k ↔
    (∃ d, Count (reversal G) (fun _ _ => 1) a b d ∧ d+2 ≤ k) ∧ k % 2 = 1 := by
  rw [Logic.feasible_iff (graph G a b ha hb),distance G a b ha hb]

theorem reach_iff (ha : valid G a) (hb : valid G b) :
    SingleCut.Reach (reversal G) a b ↔ Puzzle (test G a b) := by
  refine Iff.trans ?_ (Logic.walk_iff_edits (graph G a b ha hb))
  constructor
  · intro p
    have q : Walk (reversal G) a b := by
      induction p with
      | refl => exact .stay _
      | step e _ ih => exact .step e (ih e.2.1 hb)
    obtain ⟨d,h⟩ := q.count (fun _ _ => 1)
    exact (enter G a b ha hb h).walk
  · intro p
    obtain ⟨d,h⟩ := p.count (fun _ _ => 1)
    obtain ⟨k,r,_⟩ := extract G a b h
    have z := r.walk
    clear r p h ha hb
    induction z with
    | stay => exact .refl _
    | step e _ ih => exact .step e ih

end Bloom.Compact
