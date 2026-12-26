import Blooming.PanelStrip

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

theorem money : 0 ≤ a.μ := mul_nonneg (by norm_num) a.frame.mass_nonneg
theorem cost : a.μ ≤ 1/16 := by
  have p : a.μ ≤ a.k / 4096 := a.mass
  linarith only [p,a.tiny]

theorem slope (i : Nat) (h : i ≤ n) : (a.frame.roof i).slope ≤ a.μ :=
  (a.frame.roof_cost i h).trans (mul_le_mul_of_nonneg_left (a.frame.mass_mono h) (by norm_num))

theorem path {i j : Nat} (l : i ≤ j) (h : j ≤ n) :
    ∃ bs, Chain a.axes d s (atF i (l.trans h)) (a.frame.roof i) (atF j h) (a.frame.roof j) bs ∧
      variation bs ≤ 2 * sumTo a.frame.β j ∧
      ∀ b ∈ bs, ∃ k : Fin n, i ≤ k.val ∧ k.val < j ∧ b = (a.link k).bend s := by
  induction j,l using Nat.le_induction with
  | base =>
    have p : 0 ≤ sumTo a.frame.β i := a.frame.mass_mono (Nat.zero_le _)
    exact ⟨[],.start,mul_nonneg (by norm_num) p,by simp⟩
  | succ j l ih =>
    obtain ⟨bs,t,u,v⟩ := ih (by omega)
    let k : Fin n := ⟨j,h⟩
    have e : d.tree.parent (hinge k) = atF j (by omega) := by
      rw [a.tree,hinge,tree_parent];rfl
    rw [←e] at t
    refine ⟨(a.link k).bend s :: bs, .step (a.link k) t,?_,?_⟩
    · have z := a.frame.cost_step k
      have r : sumTo a.frame.β (j+1) = sumTo a.frame.β j + a.frame.β k :=
        increment a.frame.β k
      rw [variation,r,mul_add,add_comm (2 * sumTo a.frame.β j)]
      exact add_le_add z u
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨k,l,Nat.lt_succ_self _,rfl⟩
    obtain ⟨w,p,q,r⟩ := v _ m
    exact ⟨w,p,Nat.lt_succ_of_lt q,r⟩

theorem pack {i j : Nat} (l : i ≤ j) (h : j ≤ n) :
    ∃ bs, Packed a.axes d s (atF i (l.trans h)) (atF j h) (a.frame.roof i) (a.frame.roof j) bs a.μ ∧
      ∀ y, d.onFace (atF j h) y → ∀ b ∈ bs, 0 ≤ b.delta (a.axes.read y) := by
  obtain ⟨bs,t,u,v⟩ := a.path s l h
  refine ⟨bs,⟨t,a.ordinary _ _,a.money,a.cost,
    u.trans (mul_le_mul_of_nonneg_left (a.frame.mass_mono h) (by norm_num)),?_,?_⟩,?_⟩
  · intro b m
    obtain ⟨k,_,_,rfl⟩ := v _ m
    exact ⟨a.money,a.cost,a.slope _ k.isLt.le,a.slope _ k.isLt⟩
  · intro x hx b m
    obtain ⟨k,p,_,rfl⟩ := v _ m
    simp only [Link.bend,Bend.delta,a.frame.step_gap,sub_add_cancel_left]
    exact neg_nonpos.mpr (mul_nonneg (a.frame.pos k).le (sub_nonneg.mpr ((a.active hx).right k p)))
  intro y hy b m
  obtain ⟨k,_,q,rfl⟩ := v _ m
  simp only [Link.bend,Bend.delta,a.frame.step_gap,sub_add_cancel_left]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (a.frame.pos k).le
    (sub_nonpos.mpr ((a.active hy).left k q)))

end Strip
end
end Bloom.Spatial.Panel
