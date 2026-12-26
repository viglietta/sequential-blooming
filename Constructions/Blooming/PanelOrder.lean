import Blooming.PanelExtend
import Blooming.PanelProfile
import Blooming.EmitPlaneOrdered

namespace Bloom.Envelope.Fan
open Cert.Ref.Axes
noncomputable section
variable {n : Nat} (f : Fan n)

theorem wide {r : ℝ} (l : 787 ≤ r) (h : r ≤ 833) (i j : Fin n) (u : i < j) :
    f.D r j < f.D r i := by
  have p := f.fits i
  have q := f.fits j
  apply extend l h
  · intro z
    rcases f.seq i j u with v|⟨e,a,b,c⟩
    · linarith only [between p q v z]
    rw [← e] at q
    linarith only [within_group p q (f.common i j) f.positive a b c z,f.positive]
  rcases f.seq i j u with v|⟨e,a,b,c⟩
  · exact across p q v
  rw [← e] at q
  exact within p q (f.common i j) f.positive a b c

theorem starts (i : Fin n) : 789 < f.start i ∧ f.start i < 791 := by
  have y := robust_start (f.fits i)
  have e : f.D 788 i = result (f.data i) false := by
    have h := affine (f.data i) 788
    unfold D
    linarith only [h]
  rw [← e,f.line] at y
  have k := f.rising i
  have p : 0 < f.slope i := by linarith only [k]
  constructor
  · apply lt_of_mul_lt_mul_right _ p.le
    linarith only [y,k]
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [y,k]

end
end Bloom.Envelope.Fan

namespace Bloom.Plan.EmitPlane.Instrument
open Compact.Emit Angular.Fan Spatial
noncomputable section
variable {v : Fixed} {c : ℚ} {p : Probe} {s : Seed (size v)}

theorem true_order (hc : 0 < c) (one : c ≤ 1) (t : Triangle p)
    (u : ∀ i, s.item i = ridge c p ⟨v,i⟩)
    (b : Profile v s) (e : Fine s) :
    (e.gauge b.window).Ordered b.ordered.frame := by
  let f := fan v hc one t
  let g := e.gauge b.window
  let y := b.ordered.frame
  have r : 999/1000 ≤ g.R ∧ g.R ≤ 1001/1000 := (e.bounds b.window).1
  have d : 999/1000 ≤ g.D ∧ g.D ≤ 1001/1000 := (e.bounds b.window).2.1
  have lo (i : Fin (size v)) : y.slope i = f.slope i := by
    change ((s.item i).slope:ℝ) = _
    rw [u,(ridge_eq hc one t i).2.1]
  have st (i : Fin (size v)) : y.start i = f.start i := by
    change ((s.item i).start:ℝ) = _
    rw [u,(ridge_eq hc one t i).2.2]
  have eq (i : Fin (size v)) (x : ℝ) : g.line y i x = f.D (g.R*x) i / g.D := by
    rw [Gauge.line,Gauge.point,Gauge.slope,st,lo,f.line]
    have p := g.d
    have z := g.r
    field_simp
  have dec (x : ℝ) (l : 787 ≤ g.R*x) (h : g.R*x ≤ 833)
      (i j : Fin (size v)) (a : i < j) : g.line y j x < g.line y i x := by
    rw [eq,eq]
    exact (div_lt_div_iff_of_pos_right g.d).mpr (f.wide l h i j a)
  refine ⟨?_,?_,dec 788 (by linarith only [r]) (by linarith only [r]),
    dec 832 (by linarith only [r]) (by linarith only [r])⟩
  · intro i
    change 16/100 < g.R*y.slope i/g.D ∧ g.R*y.slope i/g.D < 17/100
    rw [lo,lt_div_iff₀ g.d,div_lt_iff₀ g.d]
    constructor <;> linarith only [r,d,mul_lt_mul_of_pos_left (f.rising i).1 g.r,
      mul_lt_mul_of_pos_left (f.rising i).2 g.r]
  intro i
  change 788 < y.start i/g.R ∧ y.start i/g.R < 792
  rw [st,lt_div_iff₀ g.r,div_lt_iff₀ g.r]
  constructor <;> linarith only [r,f.starts i]

end
end Bloom.Plan.EmitPlane.Instrument
