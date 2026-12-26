import Blooming.PanelExtrapolate
import Blooming.PanelTracks

namespace Bloom.Angular.Fan.Gauge
open Spatial Pattern Plan Spatial.Panel
noncomputable section
variable {n : Nat} {a : Axes} {r : Raw n} {f z : Mesh.Frame n}
  {g : Gauge a} (m : g.Match f z) {κ δ : ℝ}

variable (l : Bounds g z δ κ) (h : Graph a r f δ κ) (u : r.Signs)
    (s : Fin (n+16) → Time) {x : V}

theorem cap_residual (hx : dot (u.body.plane (gate n).succ) x = u.body.offset (gate n).succ)
    (t : Panel.Graph g.c u.body (gate n).succ (endSheet z (κ*g.R/g.S) (κ*830/g.S))) :
    (g.c.read x).2.2 - (z.roof n).atP (g.c.read x) =
      κ*830/g.S - (κ*g.R/g.S)*(g.c.read x).1 := by
  have e := t.tight.mp hx
  simp only [Sheet.residual,Sheet.atP,endSheet] at e ⊢
  linarith only [e]

include m l h
theorem measured (L : 999/1000 ≤ g.D ∧ g.D ≤ 2) (U : 999/1000 ≤ g.S ∧ g.S ≤ 2)
    (hx : dot (u.body.plane (gate n).succ) x = u.body.offset (gate n).succ)
    (r₀ : |dot a.R x| ≤ 5000) (d₀ : |dot a.D x| ≤ 5000) :
    ∃ y, place u.body s (gate n).succ x = place u.body s (atF 0 (Nat.zero_le n)) y ∧
      tracks a x y (rawReading s f (dot a.R x) (dot a.D x) n -
        (1-(s (gate n)).val) * κ * (dot a.R x - 830)) (20000000 * κ^2) := by
  let b := m.strip l h u
  obtain ⟨hr,hd⟩ := upper g l.edge.1 L.1 r₀ d₀
  have e := cap_residual u (z:=z) (κ:=κ) hx b.last
  have gap : |(g.c.read x).2.2 - (z.roof n).atP (g.c.read x)| ≤ 7000*(κ*g.R/g.S) := by
    rw [e,abs_le]
    obtain ⟨p,q⟩ := l.endpoints
    obtain ⟨a₁,a₂⟩ := abs_le.mp hr
    constructor <;> linarith only [p,q,l.pos,
      mul_le_mul_of_nonneg_left a₁ l.pos.le,mul_le_mul_of_nonneg_left a₂ l.pos.le]
  obtain ⟨y,t,c⟩ := b.extrapolate s hx hr hd gap
  have w := tracks_of_error g c ⟨l.edge.2.trans (by norm_num),L.2,U.2⟩
  have eq : g.S * b.detected s (gate n).succ (g.c.read x) =
      rawReading s f (dot a.R x) (dot a.D x) n -
        (1-(s (gate n)).val) * κ * (dot a.R x - 830) := by
    have eq : g.Match f b.frame := m
    have d : (g.c.read x).2.2 - (b.frame.roof n).atP (g.c.read x) =
      κ*830/g.S - (κ*g.R/g.S)*(g.c.read x).1 := e
    rw [Strip.detected,ite_eq_left rfl,mul_add,read_sensor s eq,d,(g.read_axes x).1]
    have nz := g.s.ne'
    field_simp
    ring
  have bound : b.k ≤ 2*κ := by
    change κ*g.R/g.S ≤ 2*κ
    have k : 0 < κ := pos_of_mul_pos_left ((div_pos_iff_of_pos_right g.s).mp l.pos) g.r.le
    rw [div_le_iff₀ g.s]
    linarith only [mul_le_mul_of_nonneg_left U.1 k.le,
      mul_le_mul_of_nonneg_left l.edge.2 k.le,k]
  have fee : 2 * (2200000*b.k^2) ≤ 20000000 * κ^2 := by
    nlinarith only [pow_le_pow_left₀ b.pos.le bound 2,sq_nonneg κ]
  rw [show b.axes = g.c from rfl,eq] at w
  exact ⟨y,t,w.1.trans fee,w.2.1.trans fee,w.2.2.trans fee⟩

end
end Bloom.Angular.Fan.Gauge
