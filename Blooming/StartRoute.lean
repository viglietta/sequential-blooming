import Blooming.CarriedMotion
import Blooming.Route

namespace Bloom.Route
open Logic Pattern Plan.IntegerHull Spatial
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)

theorem one_flag (f : Trace.Settings) (x : State m A) (h : Trace.Flag) :
    set t (Trace.toggle f h) x = toggle (set t f x) (flag t h) := by
  conv => rhs; rw [← write_view t (toggle _ _)]
  rw [step_flag]
  simp only [set,view_write]

theorem pre_iff (L : Check t) : Turns t L (foldedBits t) first pre ↔
    L (folded _) (Data.hingeZ (N t)) ∧
    L (toggle (folded _) (Data.hingeZ (N t))) (Data.hingeW (N t)) ∧
    L (Solid.two (Data.hingeZ (N t)) (Data.hingeW (N t))) (Data.hingeQ (N t)) := by
  simp only [pre,Turns,one_flag,init,and_true]
  rfl

theorem start_of_rows {d : Data (N t)} (ok : d.check = true) (ready : d.ready = true)
    (test : d.firstCheck (Data.hingeQ (N t)) = true)
    (car : d.carry (Data.hingeQ (N t)) (Data.hingeW (N t)) = true)
    {p : Quad} (pp : 0 < p.w)
    (b : d.band (Data.hingeQ (N t)) (Data.hingeW (N t)) p = true)
    (z : d.liftedRow (Data.hingeZ (N t)) false (neg (d.baseU (Data.hingeQ (N t)))) p 1 = true) :
    Turns t (d.signs ok).body.motion.Strict (foldedBits t) first pre :=
  (pre_iff t _).mpr ⟨Data.z_strict (d.signs ok),Data.w_strict ok ready,
    Data.third ok test car pp b z⟩

end Bloom.Route
