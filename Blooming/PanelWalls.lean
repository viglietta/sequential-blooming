import Blooming.PanelCone

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

variable {a}
theorem Clearance.avoid (b : a.Clearance) {f x} (m : member f)
    (h : f ≠ base n) (hx : d.onFace f x) (op : s (launch n) = time.finish)
    {g z} (adj : g = middle n ∨ g = wall n) (hz : d.onFace g z) :
    place d s f x ≠ place d s g z := by
  obtain ⟨y,e,u⟩ := b.toLocal.tube s m hx
  have high := b.toLocal.stand m h hx
  have dep : 0 ≤ (a.axes.read x).2.1 := le_trans (by positivity) (b.depth _ hx.1)
  obtain ⟨ρ,hr,hq,hc⟩ := b.joint
  rw [e]
  change place d s (launch n).succ y ≠ _
  rw [place_step,a.launch_parent,op]
  change place d s (middle n) ((d.hinge (launch n)).act 1 y) ≠ _
  rcases adj with rfl|rfl
  · intro hit
    have t := b.outgoing.dot_pos hr high dep u
    rw [← a.eval_at hq,a.base_tip ρ,place_inj _ _ _ hit] at t
    exact (sub_pos.mp t).not_ge (hz.1 _)
  · rw [← a.release_parent] at hz ⊢
    apply avoid_parent s hz
    have t := b.interior.dot_pos hr high dep u
    rw [← a.eval_at hq] at t
    have neg (w y : V) : dot (-w) y = -dot w y := by simp [dot];ring
    rw [neg,neg,hc] at t
    rw [a.release_parent]
    linarith only [t]

include a in
theorem moving_off_base {p : d.Point} (i : Fin n) (m : Plan.Moves s (hinge i) p) :
    p.face ≠ base n := by
  intro e
  have away : hinge i ∉ d.tree.path p.face := by
    rw [e,a.tree,base,atF,tree_path,route_F]
    simp [spine,segment,fixedRoute,hinge]
  exact m ((Plan.stationary s _ away _).trans (Plan.stationary s _ away _).symm)

end Strip
end
end Bloom.Spatial.Panel
