import Blooming.PanelOpen

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

variable {x y : V} {ρ : ℝ}

def about (d : Solid (n+16)) (s : Fin (n+16) → Time) (x : V) :=
  (d.hinge (release n)).act (s (release n)).val ((d.hinge (launch n)).act 1 x)

theorem about_at (a : Strip d) (s : Fin (n+16) → Time) (h : s (launch n) = time.finish) (x : V) :
    place d s (base n) x = place d s (wall n) (about d s x) := by
  change place d s (launch n).succ x = _
  rw [place_step,h,a.launch_parent]
  change place d s (release n).succ _ = _
  rw [place_step,a.release_parent]
  rfl

theorem at_pivot {j : Nat} (d : Solid j) (c : Chart) (i : Fin j) (t : ℝ) (x z : V)
    (p : dot (d.plane i.succ) z = d.offset i.succ)
    (q : dot (d.plane (d.tree.parent i)) z = d.offset (d.tree.parent i)) :
    c.read ((d.hinge i).act t x - z) =
      Spatial.turn (vector (c.read (d.plane i.succ)) (c.read (d.plane (d.tree.parent i))))
        t (c.read (x-z)) := by
  conv => lhs;arg 2;rhs;rw [← d.fixes i z p q t]
  simp only [Solid.hinge,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,
    c.turn_map,c.vector_map]

theorem OpenSide.above (w : a.OpenSide) {f} (m : member f) (off : f ≠ base n)
    (hx : d.onFace f x) (s : Fin (n+16) → Time) (op : s (launch n) = time.finish) :
    ∃ z, place d s f x = place d s (wall n) z ∧ d.offset (base n) < dot (d.plane (base n)) z := by
  have loc := w.toJoint.clearance.toLocal
  obtain ⟨y,e,t,bound⟩ := loc.roof m hx s
  refine ⟨about d s y,e.trans (about_at a s op _),?_⟩
  have high := loc.stand m off hx
  have dep : 0 ≤ (a.axes.read x).2.1 := le_trans (by positivity) (loc.depth _ hx.1)
  obtain ⟨ρ,hr,hq,hc⟩ := w.toJoint.clearance.joint
  obtain ⟨c,b,h,z⟩ := w.shape
  have unit : sq (capNormal c b) = 1 := by rw [← h];exact (a.axes.scalar _ _).trans (d.unit _)
  have adj := d.adjacent (release n)
  rw [a.release_parent,← a.axes.scalar,h] at adj
  change 0 < 1+dot a.splitNormal (capNormal c b) at adj
  have row : (-(-a.splitNormal.1),-(-a.splitNormal.2.1),a.splitNormal.2.2) = a.splitNormal :=
    by simp
  have z₀ := a.base_tip ρ
  rw [← z₀,← sub_pos,← dot_minus,← a.axes.scalar,a.straight]
  unfold about
  have h₁ := hq
  rw [← a.release_parent] at hc
  rw [← a.launch_parent] at h₁
  rw [at_pivot d a.axes (release n) _ _ _ hq hc,a.release_parent,h,
    at_pivot d a.axes (launch n) _ _ _ z₀ h₁,a.launch_parent]
  have first : a.axes.read (d.plane (launch n).succ) = up := a.straight
  have second : a.axes.read (d.plane (release n).succ) = a.splitNormal := rfl
  rw [first,second,show a.axes.read (d.plane (middle n)) = a.splitNormal from rfl,
    a.axes.minus,a.axes.local_world]
  have finish := above_at_release (x:=a.axes.read y-tip ρ) (k:=-a.splitNormal.1) z (by rw [row];exact w.toJoint.angle) unit
    (by rw [row];exact adj) dep
  rw [row] at finish
  refine finish ?_ ?_ ?_ ?_ ?_ (s (release n))
  · have p := w.toJoint.angle.edge
    have q := z.rise
    let r := a.axes.read x
    let u := a.axes.read y
    have inc : 0 < u.1 - ρ + r.2.1/100 :=
      by unfold r u;linarith only [hr,high,(abs_le.mp t.moveR).1]
    have k := mul_pos (neg_pos.mpr p.2) inc
    have l := mul_le_mul_of_nonneg_right (neg_le.mpr p.1) dep
    have v := (abs_le.mp t.moveD).1
    have d : 0 ≤ u.2.1 := by unfold u; linarith only [v,dep]
    have y := mul_le_mul_of_nonneg_right q.1 d
    simp only [tip,Prod.fst_sub,Prod.snd_sub,sub_zero]
    unfold u r at k
    unfold u at y
    linarith only [k,l,v,y,dep]
  all_goals simp only [tip,Prod.fst_sub,Prod.snd_sub,sub_zero]
  · linarith only [(abs_le.mp t.moveD).1]
  · linarith only [(abs_le.mp t.moveD).2]
  · exact t.moveS
  exact bound

end
end Bloom.Spatial.Panel.Strip
