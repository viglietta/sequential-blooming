import Blooming.PanelWindow

namespace Bloom.Angular.Fan
open Spatial Pattern Plan Plan.EmitPlane Compact Compact.Emit Scale
noncomputable section
variable {v : Fixed} {b : Seed (Logic.N (register v))}

namespace Profile
variable (p : Profile v b) (i : Fine b)

theorem adjustment (ord : (i.gauge p.window).Ordered p.ordered.frame) :
    (i.gauge p.window).Bounds ord.frame (sideRatio p.window.axes) (kappa b.t) := by
  let g := i.gauge p.window
  have r : 999/1000 ≤ g.R ∧ g.R ≤ 1001/1000 := (i.bounds p.window).1
  have d : 999/1000 ≤ g.D ∧ g.D ≤ 1001/1000 := (i.bounds p.window).2.1
  have s : 999/1000 ≤ g.S ∧ g.S ≤ 1001/1000 := (i.bounds p.window).2.2.1
  have q : sideRatio p.window.axes ≤ 17/10 :=
    (div_le_iff₀ p.window.positive).mpr (by linarith only [p.window.depth,p.window.height])
  have k := p.small.pos
  refine ⟨r,⟨(le_div_iff₀ g.d).mpr ?_,(div_le_iff₀ g.d).mpr ?_⟩,
    div_pos (mul_pos k g.r) g.s,(div_le_iff₀ g.s).mpr ?_,
    ord.exact.load_bound k p.mass_bound r.1 d.2⟩
  · have h := mul_le_mul_of_nonneg_right (i.bounds p.window).2.2.2 g.s.le
    change 149/100 * g.D ≤ sideRatio p.window.axes*g.S
    linarith only [d,s,h]
  · change sideRatio p.window.axes*g.S ≤ 2*g.D
    linarith only [d,s,mul_le_mul_of_nonneg_right q g.s.le]
  change kappa b.t*g.R ≤ 1/8192*g.S
  linarith only [p.cap_budget,s,mul_le_mul_of_nonneg_left r.2 k.le]

theorem seam_angle (taper : (b.taper:ℝ) ≤ 1/100) (cot : (b.cot:ℝ) ≤ 9/10) :
    (i.gauge p.window).Split b.planes.raw := by
  let g := i.gauge p.window
  have r : g.R ≤ 1001/1000 := (i.bounds p.window).1.2
  have d : 999/1000 ≤ g.D := (i.bounds p.window).2.1.1
  have s : g.S ≤ 1001/1000 := (i.bounds p.window).2.2.1.2
  refine ⟨b.taper,b.cot,by exact_mod_cast p.pos,by exact_mod_cast p.cot,?_,?_,?_⟩
  · change (b.taper:ℝ)*g.R ≤ g.D/10
    linarith only [d,r,mul_le_mul_of_nonneg_right taper g.r.le]
  · change (b.cot:ℝ)*g.S ≤ 96/100*g.D
    linarith only [d,s,mul_le_mul_of_nonneg_right cot g.s.le]
  refine ⟨1,one_pos,?_,?_⟩
  · change Target.real (b.cot • b.S - b.D - b.taper • b.R) = _
    simp only [transport_sub,transport_smul,one_smul]
    rfl
  change ((-750*b.taper:ℚ):ℝ) = _
  norm_num

theorem motion (ord : (i.gauge p.window).Ordered p.ordered.frame)
    (taper : (b.taper:ℝ) ≤ 1/100) (cot : (b.cot:ℝ) ≤ 9/10)
    (s : b.planes.Positive) :
    ∃ a : Panel.Strip s.body, a.Clearance := by
  have e := (p.window.fit p.ordered).graph p.window.sound p.window.positive
  have j := ord.exact.joint (p.adjustment i ord) e s.signs (p.seam_angle i taper cot)
  exact ⟨_,j.clearance⟩

end Profile

end
end Bloom.Angular.Fan
