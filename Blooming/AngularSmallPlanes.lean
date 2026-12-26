import Blooming.AngularSmall
import Blooming.AngularSmallMotion
import Blooming.RawSolidDeterminants

namespace Bloom.Angular
open Plan Pattern Spatial Compact Compact.Emit
open Plan.Raw (qdot)
variable {n : Nat}

def planeCheck (p : Planes n) (i : Fin (n+16)) (k : Nat) :=
  let a := p.normal (face i.succ)
  let b := p.normal (face ((Pattern.tree n).parent i))
  decide (0 ≤ qdot a b) && decide
    ((4*(k:ℚ)-1)^2 * (qdot a a*qdot b b) ≤ (4*(k:ℚ)+1)^2 * (qdot a b)^2)

theorem plane_iff {p : Planes n} (s : p.Positive) (i : Fin (n+16)) (k : Nat) (pos : 1 ≤ k) :
    planeCheck p i k = true ↔ (k:ℝ) * (AngleFraction.tangent (s.body.hinge i))^2 ≤ 1/4 := by
  have m : (1:ℝ) ≤ k := by exact_mod_cast pos
  rw [AngleFraction.square]
  have ha := mag_pos (s.signs.normal_pos (face i.succ))
  have hb := mag_pos (s.signs.normal_pos (face ((Pattern.tree n).parent i)))
  change planeCheck p i k = true ↔ (k:ℝ) * Spatial.sq
    (vector (dir (Target.real (p.raw.normal (face i.succ))))
      (dir (Target.real (p.raw.normal (face ((Pattern.tree n).parent i)))))) ≤ 1/4
  rw [angle_iff (t:=k) ha hb (s.signs.adjacent i) (by linarith)]
  simp only [planeCheck,Bool.and_eq_true,decide_eq_true_eq,Spatial.sq,←Raw.cast_dot,Planes.raw]
  norm_cast

theorem planes_selector (d : Fixed) {p : Planes (Logic.N (register d))}
    (s : p.Positive) :
    planeCheck p (coord (register d) .z) (Spare.weight (register d) (spare d.m d.G.length)) = true ↔
      (Spare.weight (register d) (spare d.m d.G.length) : ℝ) *
      (AngleFraction.selectorTangent (register d) s.body)^2 ≤ 1/4 :=
  plane_iff s _ _ (Nat.le_trans (by decide : 1 ≤ 2) (ready d).enough)

end Bloom.Angular
