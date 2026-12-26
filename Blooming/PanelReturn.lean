import Blooming.PanelData

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

abbrev budget := a.k + a.μ
theorem budget_pos : 0 ≤ a.budget := add_nonneg a.pos.le a.money
theorem budget_max : a.budget ≤ 1/16 := by
  have e : a.μ ≤ a.k/4096 := a.mass
  unfold budget
  linarith only [e,a.tiny]
theorem inside (i) (h : i ≤ n) : (a.frame.roof i).slope ≤ a.budget :=
  (a.slope i h).trans (le_add_of_nonneg_left a.pos.le)

def sensor (p : V) (j : Nat) :=
    sumTo (fun i => (1-(s (hinge i)).val) * (a.frame.β i * (p.2.1 - a.frame.D p.1 i))) j

theorem descend_bounded (j : Nat) (h : j ≤ n) (p : V)
    (M : ℝ) (dep : 0 ≤ M) (lines : ∀ i : Fin n, i.val < j → p.2.1 - a.frame.D p.1 i ≤ M)
    (x : V) (bs : List Bend) (patch : Patch p a.budget bs (a.frame.roof j))
    (eq : a.axes.read x = run p bs) :
    ∃ y cs, place d s (atF j h) x = place d s (atF 0 (Nat.zero_le n)) y ∧
      a.axes.read y = run p cs ∧ Patch p a.budget cs (a.frame.roof 0) ∧
      variation cs ≤ variation bs + 2 * sumTo a.frame.β j ∧
      H p cs ≤ H p bs - (a.frame.roof j).atP p + 2 * sumTo a.frame.β j * M ∧
      (a.frame.roof j).atP p + L p bs - L p cs = a.sensor s p j := by
  induction j generalizing x bs with
  | zero =>
    refine ⟨x,bs,rfl,eq,patch,?_⟩
    simp [sensor,sumTo,Frame.roof,Sheet.atP]
  | succ j ih =>
    let i : Fin n := ⟨j,h⟩
    let b := (a.link i).outward s
    have h' := Nat.le_of_succ_le h
    have m : b.Small a.budget := ⟨a.budget_pos,a.budget_max,a.inside _ h,a.inside _ h'⟩
    let z := (d.hinge (hinge i)).act (s (hinge i)).val x
    have ez : a.axes.read z = run p (b::bs) := by
      unfold z
      rw [(a.link i).direct,eq]
      rfl
    obtain ⟨y,cs,rel,v,c,k,r,t⟩ := ih h'
      (fun u e => lines u (by omega)) z (b::bs) (.extend b m patch) ez
    have move : place d s (atF (j+1) h) x = place d s (atF j h') z := by
      change place d s (hinge i).succ x = _
      rw [place_step,a.tree,hinge,tree_parent]
      rfl
    refine ⟨y,cs,move.trans rel,v,c,?_,?_,?_⟩
    · have cost : b.variation ≤ 2 * a.frame.β i := by
        simp only [b,Bend.variation,Link.outward]
        rw [abs_sub_comm,abs_sub_comm (a.frame.roof (i.val+1)).b]
        exact a.frame.cost_step i
      rw [variation] at k
      rw [show sumTo a.frame.β (j+1) = _ from increment a.frame.β i]
      linarith only [cost,k]
    case refine_3 =>
      have r : b.delta p = a.frame.β i * (p.2.1 - a.frame.D p.1 i) := by
        change (a.frame.roof (i.val+1)).atP p - (a.frame.roof i.val).atP p = _
        rw [a.frame.step_gap,add_sub_cancel_left]
      have q : (a.frame.roof (j+1)).atP p = (a.frame.roof j).atP p +
          a.frame.β i * (p.2.1 - a.frame.D p.1 i) := a.frame.step_gap i p
      rw [L,r,show b.r = (s (hinge i)).val from rfl] at t
      unfold sensor at t ⊢
      rw [q,show ∀ w : Fin n → ℝ, sumTo w (j+1) = sumTo w j + w i from fun w => increment w i]
      linarith only [t]
    have step : b.delta p = (a.frame.roof (j+1)).atP p - (a.frame.roof j).atP p := rfl
    have l : b.delta p ≤ a.frame.β i * M := by
      change (a.frame.roof (i.val+1)).atP p - (a.frame.roof i.val).atP p ≤ _
      rw [a.frame.step_gap,add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (lines i (Nat.lt_succ_self j))
        (a.frame.pos _).le
    have cost : |b.delta p| ≤ 2 * a.frame.β i * M - b.delta p := by
      have t := mul_nonneg (a.frame.pos i).le dep
      exact abs_le.mpr ⟨by linarith only [t],by linarith only [l]⟩
    rw [Fan.H] at r
    rw [show sumTo a.frame.β (j+1) = _ from increment a.frame.β i]
    linarith only [r,cost,step]

theorem descend_sum (j : Nat) (h : j ≤ n) (p : V)
    (dep : 0 ≤ p.2.1) (lines : ∀ i : Fin n, i.val < j → 0 ≤ a.frame.D p.1 i)
    (x : V) (bs : List Bend) (patch : Patch p a.budget bs (a.frame.roof j))
    (eq : a.axes.read x = run p bs) :
    ∃ y cs, place d s (atF j h) x = place d s (atF 0 (Nat.zero_le n)) y ∧
      a.axes.read y = run p cs ∧ Patch p a.budget cs (a.frame.roof 0) ∧
      variation cs ≤ variation bs + 2 * sumTo a.frame.β j ∧
      H p cs ≤ H p bs - (a.frame.roof j).atP p + 2 * sumTo a.frame.β j * p.2.1 ∧
      (a.frame.roof j).atP p + L p bs - L p cs = a.sensor s p j := by
  exact a.descend_bounded s j h p p.2.1 dep (fun i t => sub_le_self _ (lines i t)) x bs patch eq

theorem descend (j : Nat) (h : j ≤ n) (p : V)
    (dep : 0 ≤ p.2.1) (lines : ∀ i : Fin n, i.val < j → 0 ≤ a.frame.D p.1 i)
    (x : V) (bs : List Bend) (patch : Patch p a.budget bs (a.frame.roof j))
    (eq : a.axes.read x = run p bs) :
    ∃ y cs, place d s (atF j h) x = place d s (atF 0 (Nat.zero_le n)) y ∧
      a.axes.read y = run p cs ∧ Patch p a.budget cs (a.frame.roof 0) ∧
      variation cs ≤ variation bs + 2 * sumTo a.frame.β j ∧
      H p cs ≤ H p bs - (a.frame.roof j).atP p + 2 * sumTo a.frame.β j * p.2.1 := by
  obtain ⟨y,cs,r,v,c,k,l,_⟩ := a.descend_sum s j h p dep lines x bs patch eq
  exact ⟨y,cs,r,v,c,k,l⟩

end Strip
end
end Bloom.Spatial.Panel
