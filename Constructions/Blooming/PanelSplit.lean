import Blooming.PanelBounds

namespace Bloom.Angular.Fan.Gauge
open Spatial Pattern Plan
noncomputable section
variable {n : Nat} {a : Axes} {r : Raw n} {f z : Mesh.Frame n}
  {g : Gauge a} (m : g.Match f z) {κ δ : ℝ}

open Spatial.Panel
structure Split (g : Gauge a) (r : Raw n) : Prop where
  eq : ∃ k t : ℝ, 0 < k ∧ 0 ≤ t ∧ k*g.R ≤ g.D/10 ∧ t*g.S ≤ 96/100*g.D ∧
    Support r I (t • a.S - a.D - k • a.R) (-750*k)

theorem steep {x u v : ℝ} (a : 0 ≤ x) (b : 0 ≤ u) (c : 0 ≤ v)
    (lo : x ≤ u/10) (hi : v ≤ 96/100*u)
    (eq : x*x + u*u + v*v = 1) : 71/100 ≤ u := by
  have h := mul_self_le_mul_self a lo
  have j := mul_self_le_mul_self c hi
  by_contra! q
  linarith only [h,j,eq,mul_self_le_mul_self b q.le]

variable (l : Bounds g z δ κ) (h : Graph a r f δ κ) (s : r.Signs)
theorem Match.joint (u : Split g r) : (m.strip l h s).Joint := by
  obtain ⟨k,t,k0,t0,tiny,tilt,row⟩ := u.eq
  obtain ⟨d,p,j,e⟩ := row.row s g.c
  rw [g.c.minus,g.c.minus,g.c.times,g.c.times,g.height,g.depth,g.radial] at j
  have normal : (m.strip l h s).splitNormal =
      (-(d*(k*g.R)), -(d*g.D), d*(t*g.S)) := by
    change g.c.read (s.body.plane (number I)) = _
    rw [j]
    ext <;> simp
  obtain ⟨wall,side⟩ := wall_data h s g
  have p₁ := mul_pos p (mul_pos k0 g.r)
  have p₂ := mul_pos p g.d
  have p₃ := mul_nonneg p.le (mul_nonneg t0 g.s.le)
  have unit : Spatial.sq (m.strip l h s).splitNormal = 1 :=
    (g.c.scalar _ _).trans (s.body.unit _)
  rw [normal] at unit
  simp only [Spatial.sq,dot,neg_mul_neg] at unit
  refine ⟨l.small,add_le_add le_rfl l.endpoints.1,?_,wall,⟨_,l.side.1,l.side.2,side⟩,
    by rw [normal];exact neg_neg_of_pos p₁,?_,by rw [normal];exact p₃⟩
  · refine ⟨750/g.R, (div_le_iff₀ g.r).mpr (by linarith only [l.edge]),?_⟩
    change dot (s.body.plane (number I)) (g.c.world _) = _
    rw [← g.c.scalar,j,g.c.local_world,Strip.middle,e]
    have pr := g.r
    simp [Strip.tip,dot]
    field_simp
  rw [normal]
  apply neg_le_neg
  exact steep p₁.le p₂.le p₃ (by linarith only [mul_le_mul_of_nonneg_left tiny p.le])
    (by linarith only [mul_le_mul_of_nonneg_left tilt p.le]) unit

end
end Bloom.Angular.Fan.Gauge
