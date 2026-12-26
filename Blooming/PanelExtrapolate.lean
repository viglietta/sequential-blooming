import Blooming.PanelSensor

namespace Bloom.Spatial.Panel.Strip
open Pattern
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

open Mesh Fan

theorem read_ceiling {b : Frame n} {p : V} (hr : |p.1| ≤ 6000) (ht : |p.2.1| ≤ 6000)
    (i : Fin n) : p.2.1 - b.D p.1 i ≤ 8000 := by
  rw [b.line]
  have l : -7000 ≤ p.1 - b.start i := by linarith only [(abs_le.mp hr).1,(b.band i).2]
  linarith only [(abs_le.mp ht).2,(b.inc i).2,mul_le_mul_of_nonneg_right l
    (show 0 ≤ b.slope i by linarith only [(b.inc i).1])]

theorem extrapolate (a : Strip d) (s : Fin (n+16) → Time) {x : V}
    (cap : dot (d.plane (gate n).succ) x = d.offset (gate n).succ)
    (hr : |(a.axes.read x).1| ≤ 6000) (ht : |(a.axes.read x).2.1| ≤ 6000)
    (gap : |(a.axes.read x).2.2 - (a.frame.roof n).atP (a.axes.read x)| ≤ 7000*a.k) :
    ∃ y, place d s (gate n).succ x = place d s (base n) y ∧
      Error (a.axes.read x) (a.axes.read y) (a.detected s (gate n).succ (a.axes.read x)) (2200000*a.k^2) := by
  let p := a.axes.read x
  let b := a.endLink.outward s
  have h : b.Small a.budget :=
    ⟨a.budget_pos,a.budget_max,a.capSlope,a.inside _ le_rfl⟩
  let z := (d.hinge (gate n)).act (s (gate n)).val x
  have g : p.2.2 - a.cap.atP p = 0 := a.last.tight.mp cap
  obtain ⟨y,bs,u,v,t,q,l,w⟩ := a.descend_bounded s n le_rfl p 8000 (by norm_num)
    (fun i _ => read_ceiling hr ht i) z [b]
    (.extend b h (.start _ g)) (a.endLink.direct s x)
  have jump : b.delta p = p.2.2 - (a.frame.roof n).atP p :=
    congrArg (fun z => z - (a.frame.roof n).atP p) (sub_eq_zero.mp g).symm
  have same : place d s (gate n).succ x = place d s (atF n (le_refl n)) z := by
    rw [place_step,a.tree,gate,tree_parent]
    rfl
  refine ⟨y,same.trans u,?_⟩
  have vv : b.variation = a.k := by
    simp [b,Bend.variation,Link.outward,a.endA,a.endB,abs_of_pos a.pos]
  rw [variation,variation,add_zero,vv] at q
  have e : p.2.2 - L p bs = a.detected s (gate n).succ p := by
    rw [L,L,add_zero,jump,show b.r = (s (gate n)).val from rfl] at w
    rw [detected,ite_eq_left rfl,←w]
    ring
  have c : a.μ ≤ a.k/4096 := a.mass
  have h0 : Fan.H p bs ≤ 17000*a.k := by
    have j := a.frame.uniform_roof p (hr.trans (by norm_num)) (ht.trans (by norm_num)) n le_rfl
    rw [Fan.H,Fan.H,add_zero,jump] at l
    change |p.2.2 - (a.frame.roof n).atP p| ≤ _ at gap
    change 2 * Mesh.sumTo a.frame.β n ≤ a.k/4096 at c
    unfold Frame.mass at j
    linarith only [j,gap,l,a.pos,c]
  have k : 64*a.budget*Fan.H p bs ≤ 2200000*a.k^2 := by
    have f : a.budget ≤ 2*a.k := by unfold budget;linarith only [c,a.pos]
    linarith only [mul_le_mul f h0 (Fan.hpos ..) (show 0 ≤ 2*a.k by linarith only [a.pos]),
      sq_nonneg a.k]
  obtain ⟨l₁,u₁,t₁,_⟩ := uniform t a.budget_max a.budget_pos q
  change Error p _ (a.detected s _ p) _
  rw [v,←e]
  refine ⟨l₁.trans k,u₁.trans k,?_⟩
  rw [←sub_add]
  exact t₁.trans k

end
end Bloom.Spatial.Panel.Strip
