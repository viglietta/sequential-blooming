import Blooming.MeshEnds

namespace Bloom.Mesh.Frame
noncomputable section
variable {n : Nat} (f : Frame n) {r d h a κ : ℝ}

def guard (κ r d : ℝ) := f.height n r d - κ*(r-830)

structure Feasible (a κ r d h : ℝ) : Prop where
  side : 0 ≤ d+a*h
  data : ∀ k ≤ n, h ≤ f.height k r d
  endPlane : h ≤ f.guard κ r d

theorem step (i : Fin n) : f.height (i.val+1) r d =
    f.height i.val r d + f.β i*(d-f.D r i) :=
  increment (fun j => f.β j*(d-f.D r j)) i

theorem adjacent (i : Fin n) :
    (h = f.height i.val r d ∧ h = f.height (i.val+1) r d) ↔
      (d = f.D r i ∧ h = f.ridge i r) := by
  rw [f.step]
  constructor
  · rintro ⟨v,w⟩
    have k : f.β i*(d-f.D r i) = 0 := by linarith only [v,w]
    have e := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (f.pos i).ne')
    exact ⟨e,by rw [v,e];rfl⟩
  · rintro ⟨rfl,rfl⟩
    simp [ridge]

theorem ordinary (l : 788 ≤ r) (u : r ≤ 832) (i : Fin n) {k : Nat} (v : k ≤ n) :
    f.ridge i r = f.height k r (f.D r i) ↔ k = i.val ∨ k = i.val+1 := by
  have t := f.active l u i
  have w := (f.slice l u).at_break i k
  change (f.slice l u).Active (f.D r i) k ↔ _ at w
  rw [← w,ridge,← f.level l u,← f.level l u]
  exact ⟨fun e => ⟨v,fun j h => e ▸ t.2 j h⟩,fun a => le_antisymm (t.2 k v) (a.2 _ i.isLt.le)⟩

namespace Small
variable {f : Frame n} (s : f.Small a κ)
include s

theorem left_order (i j : Fin n) (v : i < j) : f.left a i < f.left a j := by
  let r := f.left a j
  have b := s.bounds j
  have l : 788 ≤ r := b.1.le
  have u : r ≤ 832 := by dsimp [r]; linarith only [b.2.1]
  have z : f.C a j r = 0 := (s.atC j).zero
  have t := f.strict r l u i j v
  have g : f.ridge j r ≤ f.ridge i r :=
    (f.minimum l u j i.val i.isLt.le).trans (f.heights t.le i.val)
  apply (s.atC i).mono.lt_iff_lt.mp
  change f.C a i (root (f.C a i) 788 832) < f.C a i r
  rw [(s.atC i).zero]
  unfold C at z ⊢
  linarith only [z,t,mul_le_mul_of_nonneg_left g s.side.le]

theorem right_order (i j : Fin n) (v : i < j) : f.right κ j < f.right κ i := by
  let r := f.right κ i
  have b := (s.bounds i).2.2
  have l : 788 ≤ r := by dsimp [r];linarith only [b.1]
  have u : r ≤ 832 := by dsimp [r];linarith only [b.2]
  have z : f.W κ i r = 0 := (s.atW i).zero
  have g := (f.slice l u).cutoff_order i j v
  rw [f.cutoff,f.cutoff] at g
  apply (s.atW j).mono.lt_iff_lt.mp
  change f.W κ j (root (f.W κ j) 788 832) < f.W κ j r
  rw [(s.atW j).zero]
  unfold W at z ⊢
  linarith only [z,g]

theorem last (i : Fin n) : f.right κ i = 830 ↔ i.val+1 = n := by
  have l : (788:ℝ) ≤ 830 := by norm_num
  have u : (830:ℝ) ≤ 832 := by norm_num
  rw [eq_comm,right,← ((s.atW i).sign 830).1,W,sub_self,mul_zero,
    zero_sub,neg_eq_zero,← f.cutoff l u]
  constructor
  · intro e
    by_contra h
    exact ((f.slice l u).first_positive i (by omega)).ne' e
  · exact (f.slice l u).last_zero i

theorem first (i : Fin n) : f.left a i = f.start i ↔ i.val = 0 := by
  have l := (f.band i).1.le
  have u : f.start i ≤ 832 := by linarith only [(f.band i).2]
  have z : f.D (f.start i) i = 0 := by rw [f.line,sub_self,zero_mul]
  rw [eq_comm,left,← ((s.atC i).sign _).1,C,z,zero_add,mul_eq_zero,
    or_iff_right s.side.ne']
  have t := f.ordinary l u i (Nat.zero_le n)
  change f.ridge i (f.start i) = 0 ↔ _ at t
  rw [t]
  omega

theorem clipped (i : Fin n) :
    (f.Feasible a κ r d h ∧ h = f.height i.val r d ∧ h = f.height (i.val+1) r d) ↔
    (f.left a i ≤ r ∧ r ≤ f.right κ i ∧ d = f.D r i ∧ h = f.ridge i r) := by
  rw [f.adjacent]
  constructor
  · rintro ⟨p,rfl,rfl⟩
    refine ⟨((s.atC i).sign r).2.1.mp p.side,((s.atW i).sign r).2.2.mp ?_,rfl,rfl⟩
    have t := p.endPlane
    unfold guard at t
    unfold W diff
    linarith only [t]
  · rintro ⟨l,u,rfl,rfl⟩
    have b := s.bounds i
    have t := ((s.atW i).sign r).2.2.mpr u
    unfold W diff at t
    exact ⟨⟨((s.atC i).sign r).2.1.mpr l,
      f.minimum (b.1.le.trans l) (by linarith only [u,b.2.2.2]) i,
      by unfold guard;linarith only [t]⟩,rfl,rfl⟩

theorem incidence (i : Fin n) (p : f.Feasible a κ r d h)
    (e : h = f.height i.val r d) (m : h = f.height (i.val+1) r d) :
    (d+a*h = 0 ↔ r = f.left a i) ∧ (h = f.guard κ r d ↔ r = f.right κ i) ∧
    ∀ k ≤ n, h = f.height k r d ↔ k = i.val ∨ k = i.val+1 := by
  obtain ⟨l,u,rfl,rfl⟩ := (s.clipped i).mp ⟨p,e,m⟩
  have b := s.bounds i
  refine ⟨((s.atC i).sign r).1,?_,fun k v =>
    f.ordinary (b.1.le.trans l) (by linarith only [u,b.2.2.2]) i v⟩
  rw [right,← ((s.atW i).sign _).1]
  unfold guard W diff
  constructor <;> intro t <;> linarith only [t]

theorem span (i : Fin n) : 37 < f.right κ i - f.left a i := by
  linarith only [(s.bounds i).2.1,(s.bounds i).2.2.1]

end Small
end
end Bloom.Mesh.Frame
