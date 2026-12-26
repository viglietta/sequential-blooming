import Blooming.PanelTilt

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

theorem straight :
    a.axes.read (d.plane (base n)) = up := by
  rw [(a.ordinary _ (Nat.zero_le n)).normal]
  simp [Frame.roof,Sheet.up,Sheet.len,Sheet.raw,up]

abbrev splitNormal := a.axes.read (d.plane (middle n))

theorem read_pull (x : V) :
    a.axes.read (pull d (launch n) x) =
      Spatial.turn (vector a.splitNormal up) 1 (a.axes.read x) := by
  rw [pull,a.axes.turn_map,a.axes.vector_map,a.launch_parent]
  change Spatial.turn (vector a.splitNormal (a.axes.read (d.plane (base n)))) _ _ = _
  rw [a.straight]

structure Joint (a : Strip d) : Prop where
  small : a.k ≤ 1/8192
  capH : (a.frame.roof n).h + 792*a.k ≤ a.cap.h
  pivot : ∃ ρ ≤ 751, dot (d.plane (middle n)) (a.axes.world (tip ρ)) = d.offset (middle n)
  origin : d.offset (wall n) = 0
  side : ∃ δ : ℝ, 149/100 ≤ δ ∧ δ ≤ 2 ∧
    ∃ w : ℝ, 0 < w ∧ a.axes.read (-d.plane (wall n)) = w • ((0,1,δ) : V)
  edge : a.splitNormal.1 < 0
  face : a.splitNormal.2.1 ≤ -(71/100)
  top : 0 ≤ a.splitNormal.2.2

variable {a}
theorem Joint.angle (b : a.Joint) : Angle a.splitNormal := by
  have u : sq a.splitNormal = 1 := a.axes.scalar _ _ |>.trans (d.unit _)
  have v := u
  simp only [sq,dot] at v
  exact ⟨u,⟨by nlinarith,b.edge⟩,⟨by nlinarith,b.face⟩,b.top,by nlinarith⟩

theorem Positive.smul {x : V} (b : Positive x) {w : ℝ} (h : 0 < w) : Positive (w • x) := by
  refine ⟨mul_pos h b.r,?_⟩
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos h]
  linarith only [mul_le_mul_of_nonneg_left b.margin h.le]

theorem Joint.clearance (b : a.Joint) : a.Clearance := by
  obtain ⟨δ,l,h,w,t,e⟩ := b.side
  obtain ⟨ρ,hr,z⟩ := b.pivot
  have side (x : V) :
      -dot (d.plane (wall n)) x = w * ((a.axes.read x).2.1 + δ * (a.axes.read x).2.2) := by
    rw [← show dot (-d.plane (wall n)) x = -dot (d.plane (wall n)) x by simp [dot];ring,
      ← a.axes.scalar,e,dot_left]
    simp [dot]
  refine ⟨⟨b.small,b.capH,?_⟩,⟨ρ,hr,z,?_⟩,?_,?_⟩
  · intro x hx
    have neg : (a.axes.read x).2.2 ≤ 0 := by
      have k := (a.ordinary _ (Nat.zero_le n)).below hx
      simpa [Frame.roof,Sheet.residual,Sheet.atP] using k
    have g := hx (wall n)
    rw [b.origin] at g
    have p := neg_nonneg.mpr g
    rw [side] at p
    rw [abs_of_nonpos neg]
    linarith only [nonneg_of_mul_nonneg_right p t,mul_le_mul_of_nonpos_right l neg]
  · have u := side (a.axes.world (tip ρ))
    rw [a.axes.local_world] at u
    simpa [tip,b.origin] using u
  · rw [a.read_pull,a.straight]
    exact b.angle.first
  rw [a.read_pull,e,turn_smul]
  exact (b.angle.second l h).smul t

end Strip
end
end Bloom.Spatial.Panel
