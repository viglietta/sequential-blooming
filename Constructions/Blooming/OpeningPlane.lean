import Blooming.CornerCone
import Blooming.PlanContact

namespace Bloom.Spatial.Solid
open Corner
noncomputable section

theorem linear_cross (t : ℝ) (a x : V) : cross (t • a) x = t • cross a x := by
  ext <;> simp [cross] <;> ring

theorem lift_normal {a b x : V} (u : sq a = 1) (eq : dot a x = 0)
    (neg : dot b x < 0) (adj : 0 < 1+dot a b) {t : ℝ} (p : 0 < t) :
    0 < dot a (turn (vector a b) t x) := by
  let w := vector a b
  have cr (y : V) : cross w y =
      (1+dot a b)⁻¹ • (dot a y • b - dot b y • a) := by
    rw [show w = (1+dot a b)⁻¹ • cross a b from rfl,linear_cross,double_cross]
  change dot a a = 1 at u
  have v : 0 < dot a (cross w x) := by
    rw [cr,mul,dot_diff,mul,mul,eq,u,zero_mul,mul_one,zero_sub]
    exact mul_pos (inv_pos.mpr adj) (neg_pos.mpr neg)
  have z : dot a (cross w (cross w x)) = 0 := by
    rw [cr,mul,dot_diff,mul,mul,cr,mul,mul,dot_diff,dot_diff,mul,mul,mul,mul,eq]
    rw [show dot b a = dot a b by simp [dot];ring]
    ring
  change 0 < dot a (turn w t x)
  rw [turn,plus,plus,mul,mul,z,mul_zero,add_zero,eq,zero_add]
  exact mul_pos (div_pos (by positivity) (denom_pos _ _)) v

variable {n : Nat} {d : Solid n} {i : Fin n}
theorem leaves_support {x : V} (onF : d.onFace i.succ x)
    (off : (d.hinge i).act 0 x ≠ (d.hinge i).act 1 x)
    {t : ℝ} (p : 0 < t) :
    d.offset i.succ < dot (d.plane i.succ) ((d.hinge i).act t x) := by
  have inside : dot (d.plane (d.tree.parent i)) x < d.offset (d.tree.parent i) := by
    apply lt_of_le_of_ne (onF.1 _)
    intro e
    exact off ((d.fixes i x onF.2 e 0).trans (d.fixes i x onF.2 e 1).symm)
  rw [Hinge.act,plus,show (d.hinge i).origin = d.pin i by rfl,d.child]
  exact lt_add_of_pos_right _ (lift_normal (d.unit _)
    (by rw [dot_diff,onF.2,d.child,sub_self])
    (by rw [dot_diff,d.parent]; exact sub_neg.mpr inside) (d.adjacent i) p)

open Plan

theorem full_increase {x : Pose n} (op : x i = false)
    (inc : increase d (time.rest x) i time.start time.finish) : d.motion.Strict x i := by
  have put (z : Time) : Solid.put (time.rest x) i z = time.sweep x i z := by
    funext k
    simp [Solid.put,Clock.sweep,op]
  intro a b le
  have c := inc a b a.property.1 le b.property.2
  rw [put,put] at c
  exact c

def Terminal (d : Solid n) (i : Fin n) := ∀ f, i ∈ d.tree.path f → f = i.succ

theorem first_branch
    (exits : ∀ f, i ∈ d.tree.path f → f ≠ i.succ → ∀ x, d.onFace f x →
      ∀ t : Time, 0 < t.val → d.offset f < dot (d.plane f) ((d.hinge i).act t.val x)) :
    d.motion.Strict (folded _) i := by
  apply full_increase (by rfl)
  apply (split_time _ _).mpr
  intro y pos _ a b mov _ touch
  have belongs : i ∈ d.tree.path a.face := by
    by_contra h
    exact mov ((stationary _ _ h _).trans (stationary _ _ h _).symm)
  have placed (z : Time) : loc (time.rest (folded _)) i a z = (d.hinge i).act z.val a.p := by
    obtain ⟨v,next,eq⟩ := d.tree.split belongs
    change d.action.place _ (d.tree.path a.face) a.p = _
    rw [eq,Action.append,outside _ _ (d.tree.prior _)]
    change d.action.place _ _ (d.action.act i (put _ i z i) (d.action.place _ v _)) = _
    rw [outside _ _ next,show put (time.rest (folded _)) i z i = z by simp [put]]
    have base (l : List (Fin n)) (x : V) : d.action.place (time.rest (folded n)) l x = x :=
      d.action.folded_place _ _
    rw [base,base]
    rfl
  have off : (d.hinge i).act 0 a.p ≠ (d.hinge i).act 1 a.p := by
    intro eq
    apply mov
    rw [placed,placed]
    exact eq
  have h : d.offset a.face < dot (d.plane a.face) ((d.hinge i).act y.val a.p) := by
    by_cases e : a.face = i.succ
    · have a0 := a.mem
      rw [e] at a0 ⊢
      exact leaves_support a0 off pos
    exact exits _ belongs e _ a.mem y pos
  rw [← placed,touch,d.initial] at h
  exact h.not_ge (b.mem.1 _)

theorem first_turn (leaf : d.Terminal i) : d.motion.Strict (folded _) i :=
  first_branch (fun f path proper => False.elim (proper (leaf f path)))

theorem of_no_children (h : ∀ j, d.tree.parent j ≠ i.succ) : d.Terminal i := by
  apply d.tree.visit (P:=fun f => i ∈ d.tree.path f → f = i.succ)
  · simp [d.tree.root]
  intro j ih a
  rw [d.tree.step,List.mem_append,List.mem_singleton] at a
  rcases a with u|rfl
  · exact (h j (ih u)).elim
  rfl

end
end Bloom.Spatial.Solid
