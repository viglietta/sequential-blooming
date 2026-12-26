import Blooming.BranchAxis
import Blooming.FaceBounds

namespace Bloom.Plan.Raw.Signs
open Spatial Pattern Target Branch
noncomputable section
variable {n : Nat} {r : Raw n} (s : r.Signs)

private theorem margin {α : Type} {L : List α} {test : α → Prop} {v : α → ℝ}
    (h : ∀ x ∈ L, test x → 0 < v x) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ L, test x → c ≤ v x := by
  induction L with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons a l ih =>
    obtain ⟨c,pos,good⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    by_cases e : test a
    · refine ⟨min c (v a),lt_min pos (h _ List.mem_cons_self e),fun x hx tx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|v'
      · exact min_le_right _ _
      exact (min_le_left ..).trans (good _ v' tx)
    refine ⟨c,pos,fun x hx tx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|v'
    · exact (e tx).elim
    exact good _ v' tx

theorem above (f : Face n) {a p : V}
    (each : ∀ x ∈ vertices n, f ∈ corners x → 0 < dot a (real (r.locate x) - p))
    {y : V} (hy : s.body.onFace (number f) y) : 0 < dot a (y-p) := by
  obtain ⟨c,pos,h⟩ := margin (test:=fun x => f ∈ corners x)
    (v:=fun x => dot a (real (r.locate x)-p)) each
  have neg (v : V) : dot (-a) v = -dot a v := by simp [dot];ring
  have cap : dot (-a) y ≤ -(c+dot a p) := by
    apply s.on_face _ _ hy
    intro x hx tx
    have q := h x hx tx
    rw [Solid.dot_diff] at q
    rw [neg]
    linarith only [q]
  rw [neg] at cap
  rw [Solid.dot_diff]
  linarith only [pos,cap]

def Proper (i : Fin (n+16)) (f : Face n) :=
  i ∈ (Pattern.tree n).path (number f) ∧ number f ≠ i.succ

instance (i : Fin (n+16)) (f : Face n) : Decidable (Proper i f) := by
  unfold Proper
  infer_instance

theorem branch (i : Fin (n+16))
    (acute : 0 < dot (real (r.childForm i)) (real (r.parentForm i)))
    (passes : ∀ f, Proper i f → ∀ x ∈ vertices n, f ∈ corners x →
      let a := real (r.childForm i)
      let b := real (r.parentForm i)
      let v := real (r.normal f)
      let y := real (r.locate x) - real (r.pin i)
      0 < dot (drift v (cross a b)) y ∧ 0 < dot (finish v a b) y) :
    s.body.motion.Strict (folded _) i := by
  apply Solid.first_branch
  intro j onPath child y hy t pos
  let f := face j
  have eq : number f = j := number_face _
  have good : Proper i f := by rw [Proper,eq]; exact ⟨onPath,child⟩
  have h : s.body.onFace (number f) y := by rw [eq]; exact hy
  have start := s.above f (fun x hx tx => (passes f good x hx tx).1) h
  have stop := s.above f (fun x hx tx => (passes f good x hx tx).2) h
  have gain := progress (s.normal_pos _) (s.normal_pos _) acute start stop pos t.property.2
  rw [← hy.2]
  change dot (r.plane f) y < dot (r.plane f)
    (real (r.pin i) + turn (vector (dir (real (r.childForm i))) (dir (real (r.parentForm i))))
      t.val (y - real (r.pin i)))
  rw [plane_dot,plane_dot,Corner.plus]
  apply mul_lt_mul_of_pos_left _ (s.factor_pos f)
  rw [Solid.dot_diff] at gain
  exact sub_lt_iff_lt_add'.mp gain

end
end Bloom.Plan.Raw.Signs
