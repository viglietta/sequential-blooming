import BloomSupport

namespace Bloom.Checking.Geometry
open Bloom Spatial
noncomputable section
set_option maxHeartbeats 700000
variable {n : Nat} {d : Solid n} {p q u : V}

private theorem escapes {x y r : ℝ} (hy : y ≠ 0) (start : x*x ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ r < (x + t*y)*(x + t*y) := by
  have smaller (u : ℝ) (g : u*u ≤ r) : -r - 1 < u ∧ u < r + 1 := by
    constructor <;> nlinarith [sq_nonneg (u+1),sq_nonneg (u-1),sq_nonneg u]
  obtain ⟨lo,hi⟩ := smaller x start
  rcases lt_or_gt_of_ne hy with neg | pos
  · let t := (-r - 1 - x)/y
    refine ⟨t,div_nonneg_of_nonpos (by linarith) neg.le,?_⟩
    have eq : x + t*y = -r-1 := by unfold t; rw [div_mul_cancel₀ _ hy]; ring
    exact lt_of_not_ge fun e => (ne_of_lt (smaller _ e).1) eq.symm
  · let t := (r + 1 - x)/y
    refine ⟨t,div_nonneg (by linarith) pos.le,?_⟩
    have eq : x + t*y = r+1 := by unfold t; rw [div_mul_cancel₀ _ hy]; ring
    exact lt_of_not_ge fun e => (ne_of_lt (smaller _ e).2) eq

theorem dot_line (w p u : V) (t : ℝ) :
    dot w (p + t • u) = dot w p + t * dot w u := by simp [dot]; ring

private theorem blocked (s : d.Input) (hp : d.contains p) (ne : u ≠ 0) :
    ∃ f, 0 < dot (d.plane f) u := by
  by_contra! bad
  obtain ⟨r,b⟩ := s.bounded
  obtain ⟨k,hk⟩ := coord_ne ne
  have z : coord k 0 = 0 := by unfold coord; split_ifs <;> rfl
  rw [z] at hk
  obtain ⟨t,pos,lt⟩ := escapes hk (coord_bound p (b p hp) k)
  have hit : d.contains (p+t • u) := by
    intro g
    rw [dot_line]
    exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos (bad g))) (hp g)
  rw [← coord_line] at lt
  exact lt.not_ge (coord_bound _ (b _ hit) k)

private theorem hit (s : d.Input) (hp : d.contains p) (ne : u ≠ 0)
    (parallel : ∀ f, d.onFace f p → dot (d.plane f) u = 0) :
    ∃ t : ℝ, 0 < t ∧ d.contains (p+t • u) ∧
      ∃ f, d.onFace f (p+t • u) ∧ ¬d.onFace f p := by
  let pos := Finset.univ.filter fun f => 0 < dot (d.plane f) u
  let ratio (f : Fin (n+1)) := (d.offset f - dot (d.plane f) p) / dot (d.plane f) u
  have nonempty : pos.Nonempty := by
    obtain ⟨i,z⟩ := blocked s hp ne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩⟩
  obtain ⟨f,mem,least⟩ := Finset.exists_min_image pos ratio nonempty
  have up := (Finset.mem_filter.mp mem).2
  have fresh : ¬ d.onFace f p := fun m => up.ne' (parallel f m)
  have gt : 0 < ratio f := div_pos (sub_pos.mpr
    (lt_of_le_of_ne (hp f) (fun e => fresh ⟨hp,e⟩))) up
  have next : d.contains (p+ratio f • u) := by
    intro g
    rw [dot_line]
    rcases le_or_gt (dot (d.plane g) u) 0 with hn | hp'
    · exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos gt.le hn)) (hp g)
    · have le : ratio f ≤ ratio g := least g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩)
      exact le_sub_iff_add_le'.mp ((le_div_iff₀ hp').mp le)
  refine ⟨ratio f,gt,next,f,⟨next,?_⟩,fresh⟩
  rw [dot_line]
  unfold ratio
  rw [div_mul_cancel₀ _ up.ne',add_sub_cancel]

private theorem improve (s : d.Input) (hp : d.contains p) (nv : ¬ d.vertex p)
    (k : Fin 3) (b : ℝ) :
    ∃ q, d.contains q ∧ Vertex.preserves d p q ∧
      b * coord k p ≤ b * coord k q ∧ ∃ f, d.onFace f q ∧ ¬ d.onFace f p := by
  rw [Vertex.vertex_test _ hp] at nv
  push Not at nv
  obtain ⟨q,_,same,diff⟩ := nv
  have dir : ∃ u : V, u ≠ 0 ∧ (∀ f, d.onFace f p → dot (d.plane f) u = 0) ∧
      0 ≤ b * coord k u := by
    let v := p - q
    have z : v ≠ 0 := sub_ne_zero.mpr diff
    have par (f) (m : d.onFace f p) : dot (d.plane f) v = 0 := by
      rw [show v = p-q from rfl,Solid.dot_diff,m.2,(same f m).2,sub_self]
    rcases le_total 0 (b * coord k v) with l|l
    · exact ⟨v,z,par,l⟩
    · refine ⟨-v,neg_ne_zero.mpr z,?_,?_⟩
      · intro f m
        have := par f m
        simp [dot] at this ⊢
        linarith
      · rw [show coord k (-v) = -coord k v by unfold coord; split_ifs <;> rfl,mul_neg]
        exact neg_nonneg.mpr l
  obtain ⟨u,ne,parallel,inc⟩ := dir
  obtain ⟨t,pos,z,fresh⟩ := hit s hp ne parallel
  refine ⟨_,z,?_,?_,fresh⟩
  · exact fun f h => ⟨z,by rw [dot_line,h.2,parallel f h,mul_zero,add_zero]⟩
  · rw [coord_line,mul_add]
    exact le_add_of_nonneg_right (by rw [mul_left_comm]; exact mul_nonneg pos.le inc)

theorem supporting_vertex (s : d.Input) (hp : d.contains p) (k : Fin 3) (b : ℝ) :
    ∃ q, d.vertex q ∧ Vertex.preserves d p q ∧ b * coord k p ≤ b * coord k q := by
  classical
  let missing (x : V) := Finset.univ.filter fun f => ¬ d.onFace f x
  suffices ∀ m : Nat, ∀ x, d.contains x → (missing x).card ≤ m →
      ∃ q, d.vertex q ∧ Vertex.preserves d x q ∧ b * coord k x ≤ b * coord k q from
    this _ p hp le_rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hx lim
    by_cases v : d.vertex x
    · exact ⟨x,v,fun _ a => a,le_rfl⟩
    obtain ⟨y,hy,more,le,f,new,no⟩ := improve s hx v k b
    have sub : missing y ⊂ missing x := by
      constructor
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z => (Finset.mem_filter.mp hi).2 (more i z)⟩
      · intro h
        exact (Finset.mem_filter.mp (h (show f ∈ missing x from
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩))).2 new
    obtain ⟨z,ext,old,lt⟩ := ih _ (lt_of_lt_of_le (Finset.card_lt_card sub) lim) y hy le_rfl
    exact ⟨z,ext,fun i t => old i (more i t),le.trans lt⟩

end
end Bloom.Checking.Geometry
