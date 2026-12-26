import Blooming.ScaleUniform
import Blooming.ScaleBudget

namespace Bloom.Scale
noncomputable section
open MachineGraph
variable {E : Type} [NormedAddCommGroup E]

theorem for_circuits {C R τ : ℝ} (cp : 1 ≤ C) (rp : 0 < R) (tp : 0 < τ) :
    ∃ d, ∀ {m : ℕ} (p : Digits.Expr m) (i j : Fin m),
      let t := p.test i j
      let B : ℝ := scaleBudget t
      let S := weightTotal t
      ∃ e ≤ d + 80 + 14*Logic.N t,
        let s := dyadic e
        Small B (dyadic d) s ∧ dyadic d / (2*B^2) < s ∧
        sigma S s / kappa s * (Logic.H t:ℝ) ≤ dyadic d ∧
        (kappa s + sigma S s)^2 ≤ 4 * offset s ∧
        ∀ (f Φ J D : E → E) (x : E), Model f Φ J D x C R (nu B s) →
          let y := correction Φ D x
          let z := correction Φ D y
          ‖y-x‖ ≤ C^2*nu B s ∧ ‖z-x‖ ≤ 2*C^2*nu B s ∧
          ‖Φ y‖ ≤ 5*C^5*(nu B s)^2 ∧ ‖Φ z‖ ≤ 25*C^9*err B s ∧
          ∀ u v w : E, ‖u‖ ≤ C*offset s → ‖v‖ ≤ C*(sigma S s * nu B s) →
            ‖w‖ ≤ C*(B*eps s*nu B s) → ‖Φ z + u + v + w‖ ≤ τ*eps s := by
  obtain ⟨d,h⟩ := choose_constant cp rp tp
  refine ⟨d,?_⟩
  intro m p i j t B S
  obtain ⟨e,prec,small,lo,_⟩ := circuit_step p i j d
  obtain ⟨s0,s1,p0,p1,_⟩ := ranges t
  refine ⟨e,prec,small,lo,(small.spacing s1 p1 p0.le).2,small.tilt s1 s0,?_⟩
  intro f Φ J D x model y z
  obtain ⟨a,b,c,g⟩ := calibrate small h model
  exact ⟨a,b,c,g,fun _ _ _ => charge small h model s1⟩

end
end Bloom.Scale
