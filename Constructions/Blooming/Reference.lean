import Blooming.Sheet
import Bloom.CertOrder
namespace Bloom.Cert
noncomputable section

def realRoot : Root ℝ where
  sqrt := Real.sqrt
  positive _ _ := Real.sqrt_nonneg _
  square _ h := by rw [←sq,Real.sq_sqrt h]

theorem blocked_real {vals : Ref.Param → ℝ} (box : Brackets Ref.bounds vals)
    (s : Trace.Settings) (i : Trace.Flag) :
    Trace.blocked s i = true ↔ ∃ r ∈ Ref.tests, r.applies s i = true ∧ r.wellFormed = true ∧
      (Expr.row realRoot vals r.pose).Transverse :=
  Ref.blocked_iff realRoot box s i

end
end Bloom.Cert
