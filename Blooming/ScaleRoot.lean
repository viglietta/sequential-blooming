import Blooming.Scale
import Blooming.Root
import Blooming.ScaleImports

namespace Bloom.Cert.Ref.Tangent
noncomputable section
open Bloom.Scale

local instance : Fintype Param :=
  Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

def limiting (x : Point) : Point
  | .u => Expr.eval realRoot x q
  | .y => Expr.eval realRoot x g
  | .h => Expr.eval realRoot x deriv

theorem limiting_zero {x : Point} (h : Zero x) : limiting x = 0 := by
  funext i
  cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem start_corrections :
    ∃ x : Point, Brackets bounds x ∧ limiting x = 0 ∧
      ∀ (Φ J D : Point → Point) (C R v : ℝ),
        1 ≤ C → (∀ u, J (-D u) = -u) → (∀ u, ‖D u‖ ≤ C * ‖u‖) →
        ‖Φ x‖ ≤ C*v →
        (∀ y z, ‖y-x‖ ≤ R → ‖z-x‖ ≤ R →
          ‖limiting z - limiting y - J (z-y)‖ ≤ C*(‖y-x‖+‖z-x‖)*‖z-y‖) →
        (∀ y z, ‖y-x‖ ≤ R → ‖z-x‖ ≤ R →
          ‖(Φ z - limiting z) - (Φ y - limiting y)‖ ≤ C*v*‖z-y‖) →
        2*C^2*v ≤ R → 5*C^4*v ≤ 1 →
        ‖Φ (correction Φ D (correction Φ D x))‖ ≤ 25*C^9*v^3 := by
  obtain ⟨x,⟨box,h⟩,_⟩ := reference_root
  refine ⟨x,box,limiting_zero h,?_⟩
  intro Φ J D C R v cp inverse op drift slope pert a b
  have m : Model limiting Φ J D x C R v :=
    ⟨cp,limiting_zero h,inverse,op,by rwa [limiting_zero h,sub_zero],slope,pert⟩
  exact (m.twice a b).2.2.2

end
end Bloom.Cert.Ref.Tangent
