import Blooming.PanelSlab
import Blooming.AngularSmallSeedProfile

namespace Bloom.Angular.Fan
open Spatial Pattern Plan
noncomputable section
variable {n : Nat} {a : Axes} {r : Raw n} {f : Mesh.Frame n}
  {c : Chart} {u : V} {j : Face n} {b : ℝ}

theorem Support.row (h : Support r j u b) (s : r.Signs) (c : Chart) :
    ∃ t : ℝ, 0 < t ∧ c.read (s.body.plane (number j)) = t • c.read u ∧
      s.body.offset (number j) = t*b := by
  obtain ⟨p,pos,e,g⟩ := h
  refine ⟨r.factor j * p,mul_pos (s.factor_pos _) pos,?_,?_⟩
  · rw [s.plane_eq]
    change c.read (r.factor j • Target.real (r.normal j)) = _
    rw [e,smul_smul,c.times]
  rw [s.offset_eq,Raw.level,g,mul_assoc]

theorem Support.sheet (h : Support r j u b) (s : r.Signs) {c : Chart} {w : Sheet}
    {l : ℝ} (p : 0 < l) (e : c.read u = l • w.raw) (g : b = l*w.h) :
    Panel.Graph c s.body (number j) w := by
  obtain ⟨t,d,i,o⟩ := h.row s c
  rw [e,smul_smul] at i
  have one : mag (c.read (s.body.plane (number j))) = 1 :=
    mag_unit ((c.scalar _ _).trans (s.body.unit _))
  have len : mag w.raw = w.len := by
    simp [mag,Sheet.len,Sheet.raw,Spatial.sq,dot,pow_two]
    ring_nf
  rw [i,mag_scale (mul_pos d p),len] at one
  have eq : t*l = w.len⁻¹ := eq_inv_of_mul_eq_one_left one
  rw [g,← mul_assoc,eq] at o
  exact ⟨by rw [i,eq];rfl,o⟩

structure Gauge (a : Axes) where
  c : Chart
  R : ℝ
  D : ℝ
  S : ℝ
  radial : c.read a.R = (R,0,0)
  depth : c.read a.D = (0,D,0)
  height : c.read a.S = (0,0,S)
  r : 0 < R
  d : 0 < D
  s : 0 < S

namespace Gauge
variable (g : Gauge a)
structure Match (g : Gauge a) (f z : Mesh.Frame n) : Prop where
  load : ∀ i, g.S*z.β i = g.D*f.β i
  gradient : ∀ i, g.D*z.slope i = g.R*f.slope i
  start : ∀ i, g.R*z.start i = f.start i

variable {g} {z : Mesh.Frame n} (m : g.Match f z)
include m
theorem Match.convert (i : Fin n) :
    g.S * (z.β i * z.slope i) = g.R * (f.β i * f.slope i) ∧
    g.S * (z.β i * z.start i * z.slope i) = f.β i * (f.slope i * f.start i) := by
  have eq : g.S * (z.β i * z.slope i) = g.R * (f.β i * f.slope i) := by
    rw [← mul_assoc,m.load]
    linear_combination f.β i * m.gradient i
  exact ⟨eq,by rw [← m.start]; linear_combination z.start i * eq⟩
end Gauge
end
end Bloom.Angular.Fan
