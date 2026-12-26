import Blooming.PanelRows

namespace Bloom.Angular.Fan.Gauge
open Spatial Pattern Plan
noncomputable section
variable {n : Nat} {a : Axes} {r : Raw n} {f z : Mesh.Frame n}
  {g : Gauge a} (m : g.Match f z) {κ δ : ℝ}

structure Bounds (g : Gauge a) (z : Mesh.Frame n) (δ κ : ℝ) : Prop where
  edge : 999/1000 ≤ g.R ∧ g.R ≤ 1001/1000
  side : 149/100 ≤ δ*g.S/g.D ∧ δ*g.S/g.D ≤ 2
  pos : 0 < κ*g.R/g.S
  small : κ*g.R/g.S ≤ 1/8192
  load : 2*z.mass ≤ κ*g.R/g.S/4096

variable (l : Bounds g z δ κ) (h : Graph a r f δ κ) (s : r.Signs)
open Spatial.Panel

theorem Bounds.endpoints (l : Bounds g z δ κ) :
    792 * (κ*g.R/g.S) ≤ κ*830/g.S ∧ κ*830/g.S ≤ 831*(κ*g.R/g.S) := by
  have p : 0 < κ := pos_of_mul_pos_left (by simpa using (lt_div_iff₀ g.s).mp l.pos : 0 < κ*g.R) g.r.le
  simp only [← mul_div_assoc,div_le_div_iff_of_pos_right g.s]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l.edge.2 p.le,p]
  linarith only [mul_le_mul_of_nonneg_left l.edge.1 p.le,p]

include h
theorem wall_data (g : Gauge a) :
    s.body.offset (Strip.wall n) = 0 ∧
      ∃ w : ℝ, 0 < w ∧ g.c.read (-s.body.plane (Strip.wall n)) =
        w • ((0,1,δ*g.S/g.D) : V) := by
  obtain ⟨t,d,i,o⟩ := h.side.row s g.c
  rw [g.c.minus,g.c.times,g.c.times,g.depth,g.height] at i
  refine ⟨o.trans (mul_zero _),t*g.D,mul_pos d g.d,?_⟩
  rw [← neg_one_smul ℝ,g.c.times,Strip.wall,i]
  have p := g.d
  ext <;> simp
  field_simp

include m
theorem Match.panels (k) (v : k ≤ n) :
    Panel.Graph g.c s.body (atF k v) (z.roof k) :=
  (h.panel k v).sheet s g.s (m.rows k v).1 (m.rows k v).2

theorem Match.last : Panel.Graph g.c s.body (gate n).succ
    (endSheet z (κ*g.R/g.S) (κ*830/g.S)) :=
  h.guard.sheet s g.s (m.cap κ).1 (m.cap κ).2

include l
theorem Match.depth {x : V} (hx : s.body.contains x) :
    0 ≤ (g.c.read x).2.1 := by
  have base := (m.panels h s 0 (Nat.zero_le n)).below hx
  have u : (g.c.read x).2.2 ≤ 0 := by
    simpa [Sheet.residual,Mesh.Frame.roof,Sheet.atP] using base
  obtain ⟨e,w,p,i⟩ := wall_data h s g
  have t := hx (Strip.wall n)
  rw [e] at t
  have d : 0 ≤ dot (-s.body.plane (Strip.wall n)) x := by
    rw [← neg_one_smul ℝ,dot_left]
    linarith
  rw [← g.c.scalar,i,dot_left] at d
  have j := nonneg_of_mul_nonneg_right d p
  simp only [dot,zero_mul,one_mul,zero_add] at j
  linarith only [j,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ δ*g.S/g.D by linarith only [l.side]) u]

def Match.strip (m : g.Match f z) (l : Bounds g z δ κ) (h : Graph a r f δ κ) (s : r.Signs) : Strip s.body where
  tree := rfl
  axes := g.c
  frame := z
  k := κ*g.R/g.S
  cap := endSheet z (κ*g.R/g.S) (κ*830/g.S)
  pos := l.pos
  tiny := l.small.trans (by norm_num)
  mass := l.load
  endA := rfl
  endB := rfl
  ordinary := m.panels h s
  last := m.last h s
  range := by
    intro i v x hx
    have e := (m.panels h s _ v).tight.mp hx.2
    have b := (m.last h s).below hx.1
    apply z.slab _ v l.pos l.load l.endpoints.2 (m.depth l h s hx.1)
    simp only [Sheet.residual,Sheet.atP,endSheet] at b e ⊢
    linarith only [b,e]

end
end Bloom.Angular.Fan.Gauge
