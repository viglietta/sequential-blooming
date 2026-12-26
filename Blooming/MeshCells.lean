import Blooming.MeshBreaks

namespace Bloom.Mesh.Frame
noncomputable section
variable {n : Nat} (f : Frame n) {r d a κ : ℝ} {k : Nat}

def Unique (k : Nat) (r d : ℝ) := ∀ j ≤ n, j ≠ k → f.height k r d < f.height j r d

theorem unique_of_cell (l : 788 ≤ r) (u : r ≤ 832) (e : k ≤ n)
    (above : ∀ i : Fin n, i.val < k → d < f.D r i)
    (below : ∀ i : Fin n, k ≤ i.val → f.D r i < d) :
    f.Unique k r d := by
  let g := f.slice l u
  have c : g.Active d k := (g.exact_cell d k).mpr
    ⟨e,fun i j => (above i j).le,fun i j => (below i j).le⟩
  intro j v ne
  rw [← f.level l u,← f.level l u]
  refine (c.2 j v).lt_of_ne fun eq => ?_
  have t : g.Active d j := ⟨v,fun m h => eq ▸ c.2 m h⟩
  have m := (g.exact_cell d j).mp t
  rcases lt_or_gt_of_ne ne with y|y
  · exact (above ⟨j,by omega⟩ y).not_ge (m.2.2 ⟨j,by omega⟩ le_rfl)
  · exact (below ⟨k,by omega⟩ le_rfl).not_ge (m.2.1 ⟨k,by omega⟩ y)

theorem center_band (l : 800 ≤ r) (u : r ≤ 832) (i : Fin n) :
    1 < f.D r i ∧ f.D r i < 8 := by
  refine ⟨?_,(f.size (by linarith) u i).2⟩
  rw [f.line]
  have b := (f.inc i).1
  have t : 8 < r-f.start i := by linarith only [l,(f.band i).2]
  linarith only [b,mul_lt_mul_of_pos_right t (show 0 < f.slope i by linarith only [b])]

def bottom (k : Nat) (r : ℝ) :=
  if h : k < n then f.D r ⟨k,h⟩ else 1
def top (k : Nat) (r : ℝ) :=
  if h : k-1 < n ∧ 0 < k then f.D r ⟨k-1,h.1⟩ else 8

theorem room (l : 800 ≤ r) (u : r ≤ 832) (_e : k ≤ n) :
    1 ≤ f.bottom k r ∧ f.bottom k r < f.top k r ∧ f.top k r ≤ 8 := by
  have b := f.center_band l u
  unfold bottom top
  split <;> split
  · exact ⟨(b _).1.le,f.strict r (by linarith) u _ _
      (show k-1 < k by omega),(b _).2.le⟩
  · exact ⟨(b _).1.le,(b _).2,le_rfl⟩
  · exact ⟨le_rfl,(b _).1,(b _).2.le⟩
  · exact ⟨le_rfl,by norm_num,le_rfl⟩

theorem center_unique (l : 800 ≤ r) (u : r ≤ 832) (e : k ≤ n)
    (a : f.bottom k r < d) (b : d < f.top k r) : f.Unique k r d := by
  have p : 788 ≤ r := by linarith
  refine f.unique_of_cell p u e (fun i m => b.trans_le ?_) (fun i m => lt_of_le_of_lt ?_ a)
  · rw [top,dite_eq_left (show k-1 < n ∧ 0 < k by omega)]
    let j : Fin n := ⟨k-1,by omega⟩
    rcases lt_or_eq_of_le (show i ≤ j from (show i.val ≤ k-1 by omega)) with h|h
    · exact (f.strict r p u i j h).le
    · exact (congrArg (f.D r) h).symm.le
  · rw [bottom,dite_eq_left (show k < n by omega)]
    let j : Fin n := ⟨k,by omega⟩
    rcases lt_or_eq_of_le (show j ≤ i from m) with h|h
    · exact (f.strict r p u j i h).le
    · exact (congrArg (f.D r) h).symm.le

namespace Small
variable {f : Frame n} (s : f.Small a κ)
include s

theorem panel (l : 800 ≤ r) (u : r ≤ 820) (e : k ≤ n) :
    f.bottom k r < f.top k r ∧ ∀ d, f.bottom k r < d → d < f.top k r →
      0 < d+a*f.height k r d ∧ f.height k r d < f.guard κ r d ∧ f.Unique k r d := by
  have p : 788 ≤ r := by linarith
  have q : r ≤ 832 := by linarith
  obtain ⟨v,w,t⟩ := f.room l q e
  refine ⟨w,fun d x y => ?_⟩
  have z : 1 < d := v.trans_lt x
  have g := (abs_le.mp (f.bound p q e (by linarith) (y.le.trans t))).1
  have b := mul_le_mul_of_nonneg_left g s.side.le
  have j := mul_le_mul_of_nonneg_right s.upper f.mass_nonneg
  have c := f.center_unique l q e x y
  refine ⟨by linarith only [b,j,z,s.budget,s.one],?_,c⟩
  have h : f.height k r d ≤ f.height n r d := by
    by_cases i : n = k
    · rw [← i]
    · exact (c n le_rfl i).le
  exact h.trans_lt (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
    s.pos (by linarith only [u]))))

end Small
end
end Bloom.Mesh.Frame
