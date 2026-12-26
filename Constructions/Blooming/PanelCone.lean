import Blooming.PanelVacate

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

structure Positive (w : V) : Prop where
  r : 0 < w.1
  margin : w.1 + 69 * |w.2.2| ≤ 99 * w.2.1

def tip (ρ : ℝ) : V := (ρ,0,0)

theorem Positive.dot_pos {w p q : V} (b : Positive w) {ρ : ℝ} (hr : ρ ≤ 751)
    (hi : 788 ≤ p.1) (dep : 0 ≤ p.2.1) (t : Tube p q) :
    0 < dot w (q-tip ρ) := by
  have u : 0 ≤ w.2.1 := by linarith only [b.r,b.margin,abs_nonneg w.2.2]
  have h : 0 < w.1 * ((q.1-ρ) + p.2.1/100) := mul_pos b.r
    (by linarith only [hr,hi,(abs_le.mp t.moveR).1])
  have k := mul_le_mul_of_nonneg_left (abs_le.mp t.moveD).1 u
  have v := mul_le_mul_of_nonneg_right b.margin dep
  have l := mul_le_mul_of_nonneg_left t.moveS (abs_nonneg w.2.2)
  rw [← abs_mul] at l
  simp only [dot,tip,Prod.fst_sub,Prod.snd_sub,sub_zero]
  linarith only [h,k,v,(abs_le.mp l).1]

abbrev base (n : Nat) := atF 0 (Nat.zero_le n)
abbrev launch (n : Nat) := idx (n:=n) (.inl .Q)
abbrev release (n : Nat) := idx (n:=n) (.inl .V)
abbrev middle (n : Nat) := number (n:=n) I
abbrev wall (n : Nat) := number (n:=n) (label .C)

include a in
theorem launch_parent : d.tree.parent (launch n) = middle n := by
  rw [a.tree,launch,tree_parent]
  rfl
include a in
theorem release_parent : d.tree.parent (release n) = wall n := by
  rw [a.tree,release,tree_parent]
  rfl

theorem Local.stand {a : Strip d} (b : a.Local) {f x} (m : member f)
    (h : f ≠ base n) (hx : d.onFace f x) :
    788 ≤ (a.axes.read x).1 := by
  rcases m with ⟨j,hj,rfl⟩|rfl
  · cases j with
    | zero => exact (h rfl).elim
    | succ j =>
      let u : Fin n := ⟨j,hj⟩
      have v : 0 ≤ (a.axes.read x).2.1 := le_trans (by positivity) (b.depth _ hx.1)
      have e := v.trans ((a.active hx).1 u (Nat.lt_succ_self j))
      rw [a.frame.line] at e
      have k := nonneg_of_mul_nonneg_left e (by linarith only [(a.frame.inc u).1])
      linarith only [k,(a.frame.band u).1]
  linarith only [b.capR hx]

structure Clearance (a : Strip d) extends a.Local where
  joint : ∃ ρ ≤ 751, dot (d.plane (middle n)) (a.axes.world (tip ρ)) = d.offset (middle n)
    ∧ dot (d.plane (wall n)) (a.axes.world (tip ρ)) = d.offset (wall n)
  outgoing : Positive (a.axes.read (pull d (launch n) (d.plane (base n))))
  interior : Positive (a.axes.read (pull d (launch n) (-d.plane (wall n))))

theorem base_tip (a : Strip d) (ρ : ℝ) :
    dot (d.plane (base n)) (a.axes.world (tip ρ)) = d.offset (base n) := by
  apply (a.ordinary _ _).tight.mpr
  rw [a.axes.local_world]
  simp [Frame.roof,Sheet.residual,Sheet.atP,tip]

theorem eval_at (a : Strip d) {ρ : ℝ}
    (h : dot (d.plane (middle n)) (a.axes.world (tip ρ)) = d.offset (middle n)) (w y : V) :
    dot w ((d.hinge (launch n)).act 1 y) - dot w (a.axes.world (tip ρ)) =
      dot (a.axes.read (pull d (launch n) w)) (a.axes.read y - tip ρ) := by
  rw [← a.launch_parent] at h
  rw [support (i:=launch n) (a.base_tip ρ) h,← a.axes.scalar,a.axes.minus,a.axes.local_world]

end Strip
end
end Bloom.Spatial.Panel
