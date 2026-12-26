import Blooming.PanelReturn

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

structure Local (a : Strip d) : Prop where
  small : a.k ≤ 1/8192
  capH : (a.frame.roof n).h + 792*a.k ≤ a.cap.h
  depth : ∀ x, d.contains x → 149/100 * |(a.axes.read x).2.2| ≤ (a.axes.read x).2.1

variable {a}
theorem Local.capR (r : a.Local) {x : V} (h : d.onFace (gate n).succ x) :
    792 ≤ (a.axes.read x).1 := by
  have l := a.last.tight.mp h.2
  have u := (a.ordinary _ le_rfl).below h.1
  simp only [Sheet.residual,Sheet.atP,a.endA,a.endB] at l u
  exact le_of_mul_le_mul_left (by linarith only [l,u,r.capH]) a.pos

theorem capSlope (a : Strip d) : a.cap.slope ≤ a.budget := by
  have b := a.slope n le_rfl
  simp only [Sheet.slope,budget,a.endA,a.endB] at b ⊢
  linarith only [b,abs_sub (a.frame.roof n).a a.k,abs_of_pos a.pos]

structure Journey (a : Strip d) (s : Fin (n+16) → Time) (f : Fin (n+17)) (x y : V)
    (bs : List Bend) : Prop where
  same : place d s f x = place d s (atF 0 (Nat.zero_le n)) y
  pos : a.axes.read y = run (a.axes.read x) bs
  patch : Patch (a.axes.read x) a.budget bs (a.frame.roof 0)
  cost : variation bs ≤ a.budget
  bound : H (a.axes.read x) bs ≤ -(a.axes.read x).2.2 + a.μ * (a.axes.read x).2.1

variable {f : Fin (n+17)} {x y : V}
def detected (a : Strip d) (f : Fin (n+17)) (p : V) : ℝ :=
  if f = (gate n).succ then a.sensor s p n +
    (1 - (s (gate n)).val) * (p.2.2 - (a.frame.roof n).atP p)
  else match face f with
    | some (.inr i) => a.sensor s p (i.val+1)
    | _ => 0

theorem detected_at (a : Strip d) (k : Nat) (u : k ≤ n) (p : V) :
    a.detected s (atF k u) p = a.sensor s p k := by
  have e : atF k u ≠ (gate n).succ := by
    cases k <;> simp [atF,number,gate,F,panel,label]
  rw [detected,ite_eq_right e,atF,face_number]
  cases k <;> rfl

theorem Local.trace (r : a.Local) (m : member f) (hx : d.onFace f x) :
    ∃ y bs, Journey a s f x y bs ∧
      (a.axes.read x).2.2 - L (a.axes.read x) bs = a.detected s f (a.axes.read x) := by
  let p := a.axes.read x
  have dep : 0 ≤ p.2.1 := le_trans (by positivity) (r.depth _ hx.1)
  rcases m with ⟨j,h,rfl⟩|rfl
  · have l : ∀ i : Fin n, i.val < j → 0 ≤ a.frame.D p.1 i :=
      fun i t => dep.trans ((a.active hx).1 i t)
    have e := (a.ordinary _ h).tight.mp hx.2
    obtain ⟨y,bs,g,u,v,k,b,w⟩ := a.descend_sum s _ h p dep l x [] (.start _ e) rfl
    have m₁ : 2 * sumTo a.frame.β j ≤ a.μ :=
      mul_le_mul_of_nonneg_left (a.frame.mass_mono h) (by norm_num)
    rw [variation,zero_add] at k
    refine ⟨y,bs,⟨g,u,v,k.trans (m₁.trans (le_add_of_nonneg_left a.pos.le)),?_⟩,?_⟩
    all_goals change p.2.2 - _ = 0 at e
    · rw [Fan.H,zero_sub,← sub_eq_zero.mp e] at b
      exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right m₁ dep))
    rw [detected_at]
    rw [L,add_zero,←sub_eq_zero.mp e] at w
    exact w
  have l : ∀ i : Fin n, i.val < n → 0 ≤ a.frame.D p.1 i := by
    intro i _
    rw [a.frame.line]
    have z : 792 ≤ p.1 := r.capR hx
    exact mul_nonneg (by linarith only [z,(a.frame.band i).2])
      (by linarith only [(a.frame.inc i).1])
  let b := a.endLink.outward s
  have h : b.Small a.budget :=
    ⟨a.budget_pos,a.budget_max,a.capSlope,a.inside _ le_rfl⟩
  let z := (d.hinge (gate n)).act (s (gate n)).val x
  have cap : p.2.2 - a.cap.atP p = 0 := a.last.tight.mp hx.2
  obtain ⟨y,bs,g,u,v,k,t,w⟩ := a.descend_sum s _ le_rfl p dep l z [b]
    (.extend b h (.start _ cap)) (a.endLink.direct s x)
  have step : place d s (gate n).succ x = place d s (atF n (le_refl n)) z := by
    rw [place_step,a.tree,gate,tree_parent]
    rfl
  refine ⟨y,bs,⟨step.trans g,u,v,?_,?_⟩,?_⟩
  · have vv : b.variation = a.k := by
      simp [b,Bend.variation,Link.outward,a.endA,a.endB,abs_of_pos a.pos]
    rw [variation,variation,add_zero,vv] at k
    exact k
  · have e : p.2.2 - (a.frame.roof n).atP p ≤ 0 := (a.ordinary _ le_rfl).below hx.1
    have del : b.delta p = p.2.2 - (a.frame.roof n).atP p :=
      congrArg (fun z => z - (a.frame.roof n).atP p) (sub_eq_zero.mp cap).symm
    rw [Fan.H,Fan.H,add_zero,del,abs_of_nonpos e] at t
    rw [neg_sub,sub_right_comm,sub_self,zero_sub] at t
    exact t
  have del : b.delta p = p.2.2 - (a.frame.roof n).atP p :=
    congrArg (fun z => z - (a.frame.roof n).atP p) (sub_eq_zero.mp cap).symm
  rw [L,L,add_zero,del,show b.r = (s (gate n)).val from rfl] at w
  rw [detected,ite_eq_left rfl,←w]
  unfold p
  ring

theorem Local.journey (r : a.Local) (m : member f) (hx : d.onFace f x) :
    ∃ y bs, Journey a s f x y bs := by
  obtain ⟨y,bs,h,_⟩ := r.trace s m hx
  exact ⟨y,bs,h⟩

end Strip
end
end Bloom.Spatial.Panel
