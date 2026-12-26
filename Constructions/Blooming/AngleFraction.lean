import Blooming.AngleFractionAxis
import Blooming.AngleFractionScale
import Blooming.PlanProbe

namespace Bloom.AngleFraction
noncomputable section
open Spatial Logic Plan Pattern Route
variable {m : Nat} {A : Type} [DecidableEq A] {v : Test m A}
    {f : Word m} {i : A} {a : A → Bool} {r : Reading.Rates}
    {d : Solid (N v+16)} {u : Time} {t c ρ : ℝ}

def selectorTangent (v : Test m A) (d : Solid (N v+16)) : ℝ :=
  tangent (d.hinge (coord v .z))

theorem measured (b : Bounds v) (p : Spare.Prepared v f i a) {x : State m A}
    (e : Entry v x) (ht : 0 < t) (small : (Spare.weight v i:ℝ)*t^2 ≤ 1/4)
    (hu : u.val = parameter t (pause v i:ℝ))
    (sh : d.tree = Pattern.tree (N v)) (fw : Forward v d.motion.Strict)
    (h : Measured v f i a r d u) : Six v f i a d u := by
  constructor
  · have good := (clears b p ht small hu.ge u.property.2).2 hu
    exact inherit_turns _ sh ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (fw.approach x e)
      (run_probes h.1 b good)
  apply (split_time _ _).mpr
  intro z lo _ y w moving away
  refine on_branch (h.2 z lo) b (by decide)
    (clears b p ht small (hu.ge.trans lo.le) z.property.2).1 y w moving away (.inl ?_)
  by_contra bad
  have out : coord v .z ∉ d.tree.path y.face := by
    rw [sh]
    intro mem
    obtain ⟨j,eq⟩ := fixedPath bad _ mem
    exact coord_ne _ .z j eq
  apply moving
  rw [stationary _ _ out,stationary _ _ out]

def instant (I : d.Input) (b : Bounds v) (p : Spare.Prepared v f i a) : Time :=
  let h := pause_inside b p
  let s := interval (positive I (coord v .z)) h.1 h.2
  ⟨_,s.1.le,s.2.le⟩

theorem exact_angle (I : d.Input) (b : Bounds v) (p : Spare.Prepared v f i a) :
    let u := instant I b p
    let t := selectorTangent v d
    (0 < u.val ∧ u.val < 1) ∧
    fraction t u.val = (pause v i:ℝ) ∧
    |(pause v i:ℝ)-u.val| ≤ t^2/4 ∧
    ∀ x, d.action.act (coord v .z) u x =
      atAngle (d.hinge (coord v .z)) (pause v i:ℝ) x := by
  intro u t
  have ht : 0 < t := positive I _
  obtain ⟨l,h⟩ := pause_inside b p
  have w : fraction t u.val = (pause v i:ℝ) := fraction_parameter ht l.le h.le
  exact ⟨interval ht l h,w,w ▸ quarter ht u.property.1 u.property.2,
    fun x => exact_stop ht l.le h.le x⟩

theorem certificate (I : d.Input) (b : Bounds v) (p : Spare.Prepared v f i a)
    {x : State m A} (e : Entry v x)
    (sh : d.tree = Pattern.tree (N v)) (fw : Forward v d.motion.Strict)
    (small : (Spare.weight v i:ℝ)*(selectorTangent v d)^2 ≤ 1/4)
    (h : Measured v f i a r d (instant I b p)) :
    Runs d (coord v .z) (instant I b p) (time.rest (folded _)) (time.rest (flat _))
      (order v f i a) :=
  Plan.certificate _ _ _ _ fw p (exact_angle I b p).1
    (measured b p e (positive I _) small rfl sh fw h)

theorem at_design_scale (I : d.Input) (b : Bounds v) (p : Spare.Prepared v f i a)
    {x : State m A} (e : Entry v x)
    (sh : d.tree = Pattern.tree (N v)) (fw : Forward v d.motion.Strict)
    (sc : Scale.Small (MachineGraph.scaleBudget v) c ρ)
    (lim : selectorTangent v d ≤ 2*Scale.halfTangent (M v) ρ)
    (h : Measured v f i a r d (instant I b p)) :
    Runs d (coord v .z) (instant I b p) (time.rest (folded _)) (time.rest (flat _))
      (order v f i a) ∧ d.Net ∧ (order v f i a).length = N v+16+1 := by
  have path := certificate I b p e sh fw
    (design b p sc (positive I _).le lim) h
  exact ⟨path,Solid.one_pause (exact_angle I b p).1 path.paused⟩

end
end Bloom.AngleFraction
