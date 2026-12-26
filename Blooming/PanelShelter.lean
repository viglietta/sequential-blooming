import Blooming.PanelOpen
import Blooming.PanelProfile
namespace Bloom.Angular.Fan
open Spatial Pattern Plan Plan.EmitPlane Compact Compact.Emit Scale
noncomputable section
variable {v : Fixed} {b : Seed (Logic.N (register v))}

open Spatial.Panel Spatial.Panel.Strip
namespace Profile
variable (p : Profile v b) (i : Fine b)

set_option maxHeartbeats 700000 in
theorem shelter (ord : (i.gauge p.window).Ordered p.ordered.frame)
    (taper : (b.taper:ℝ) ≤ 1/100) (cot : (b.cot:ℝ) ≤ 9/10) (min : 7/10 ≤ (b.cot:ℝ))
    (s : b.planes.Positive) :
    ∃ a : Strip s.body, a.OpenSide := by
  let g := i.gauge p.window
  have E := (p.window.fit p.ordered).graph p.window.sound p.window.positive
  let L := p.adjustment i ord
  let A := ord.exact.strip L E s.signs
  have j : A.Joint := ord.exact.joint L E s.signs (p.seam_angle i taper cot)
  have d : 999/1000 ≤ g.D ∧ g.D ≤ 1001/1000 := (i.bounds p.window).2.1
  have z : 999/1000 ≤ g.S ∧ g.S ≤ 1001/1000 := (i.bounds p.window).2.2.1
  refine ⟨A,j,?_,?_⟩
  · have gate : Support b.planes.raw I
        ((b.cot:ℝ) • p.window.axes.S - p.window.axes.D - (b.taper:ℝ) • p.window.axes.R)
        (-750*(b.taper:ℝ)) := by
      refine ⟨1,one_pos,?_,?_⟩
      · change Target.real (b.cot • b.S - b.D - b.taper • b.R) = _
        simp only [transport_sub,transport_smul,one_smul]
        rfl
      change ((-750*b.taper:ℚ):ℝ) = _
      norm_num
    obtain ⟨w,t,x,_⟩ := gate.row s.signs g.c
    rw [g.c.minus,g.c.minus,g.c.times,g.c.times,g.height,g.depth,g.radial] at x
    have eq : A.splitNormal =
        (-(w*((b.taper:ℝ)*g.R)), -(w*g.D), w*((b.cot:ℝ)*g.S)) := by
      change g.c.read (s.signs.body.plane (number I)) = _
      rw [x]
      ext <;> simp
    have k := j.face
    rw [eq] at k ⊢
    have m : 67/100*g.D ≤ (b.cot:ℝ)*g.S := by
      linarith only [d,z,mul_le_mul_of_nonneg_right min g.s.le]
    change -(w*g.D) ≤ -(71/100) at k
    change 45/100 ≤ w*((b.cot:ℝ)*g.S)
    linarith only [k,mul_le_mul_of_nonneg_left m t.le]
  obtain ⟨w,t,x⟩ := (Gauge.wall_data E s.signs g).2
  let δ := sideRatio p.window.axes*g.S/g.D
  have low : 149/100 ≤ δ := L.side.1
  have high : δ ≤ 17/10 := by
    have q : sideRatio p.window.axes ≤ 166/100 :=
      (div_le_iff₀ p.window.positive).mpr (by linarith only [p.window.depth,p.window.height])
    exact (div_le_iff₀ g.d).mpr (by linarith only [d,z,mul_le_mul_of_nonneg_right q g.s.le])
  refine ⟨w,w*δ,?_,t,by linarith only [mul_le_mul_of_nonneg_left low t.le],
    by linarith only [mul_le_mul_of_nonneg_left high t.le]⟩
  rw [← neg_one_smul ℝ,g.c.times] at x
  rw [neg_one_smul] at x
  change g.c.read (s.signs.body.plane (Strip.wall _)) = _
  apply neg_injective
  rw [x]
  ext <;> simp [capNormal,δ]

end Profile

end
end Bloom.Angular.Fan
