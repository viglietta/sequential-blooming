import Blooming.Dilate
import Blooming.CornerAngle
import Blooming.PlanShape

namespace Bloom.Dilate
open Spatial Target AngleFraction
open Spatial.Solid (Setting)
noncomputable section
variable {n : Nat} (z : ℚ) (hz : 0 < z) {d : Solid n}

theorem rotation (w x : V) (t : ℝ) :
    rodrigues w t ((z:ℝ) • x) = (z:ℝ) • rodrigues w t x := by
  simp only [rodrigues,cross_smul,smul_add,smul_smul,mul_comm]

theorem atAngle_scale (i : Fin n) (r : ℝ) (x : V) :
    atAngle ((solid z d).hinge i) r ((z:ℝ) • x) =
      (z:ℝ) • atAngle (d.hinge i) r x := by
  let w := direction (d.hinge i)
  let t := r * angle (d.hinge i)
  change (z:ℝ) • d.pin i + rodrigues w t ((z:ℝ) • x - (z:ℝ) • d.pin i) =
    (z:ℝ) • (d.pin i + rodrigues w t (x-d.pin i))
  rw [← smul_sub,rotation,smul_add]

include hz

theorem subturn (s t : Setting n) (i : Fin n) :
    (solid z d).Subturn s t i ↔ d.Subturn s t i := by
  apply and_congr_right
  exact fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    contact z hz d _ _

theorem runs {j : Fin n} {u : Time} {s t : Setting n} {l : List (Fin n)} :
    Plan.Runs (solid z d) j u s t l ↔ Plan.Runs d j u s t l := by
  constructor
  · intro h
    induction h with
    | done => exact .done _
    | step a b _ ih => exact .step ((subturn z hz ..).mp a) b ih
  · intro h
    induction h with
    | done => exact .done _
    | step a b _ ih => exact .step ((subturn z hz ..).mpr a) b ih

theorem segments {s t : Setting n} {k : Nat} :
    (solid z d).Segments s t k ↔ d.Segments s t k := by
  constructor
  · intro h
    induction h with
    | done => exact .done _
    | move a _ ih => exact .move ((subturn z hz ..).mp a) ih
  · intro h
    induction h with
    | done => exact .done _
    | move a _ ih => exact .move ((subturn z hz ..).mpr a) ih

def supplied (a : Angular.Supplied n) : Angular.Supplied n where
  drawing := drawing z hz a.drawing
  index := a.index
  stop := a.stop
  whenPaused := a.whenPaused
  interior := a.interior
  proper := a.proper
  angle x := by
    obtain ⟨x,rfl⟩ := onto z hz x
    exact (act z a.drawing.solid _ _ _).trans
      ((congrArg (fun y : V => (z:ℝ) • y) (a.angle x)).trans
        (atAngle_scale z (d:=a.drawing.solid) _ _ _).symm)
  sequence := a.sequence
  valid := (runs z hz).mpr a.valid

theorem optimal (a : Angular.Supplied n) :
    (supplied z hz a).optimal ↔ a.optimal :=
  forall_congr' fun _ => imp_congr (segments z hz) Iff.rfl

def shape {D : Solid (n+16)} (s : Plan.Shape (n:=n) D) :
    Plan.Shape (n:=n) (solid z D) where
  positive := s.positive
  fixed := s.fixed
  locate x := point z (s.locate x)
  distinct x hx y hy h := by
    rw [real_point,real_point,cancel z hz] at h
    exact s.distinct x hx y hy h
  complete p := by
    simpa only [Plan.Shape.points,List.map_map,Function.comp_def]
      using exactList z hz D s.points s.exactList p
  faces x hx f := by
    rw [real_point,face z hz]
    exact s.faces x hx f

end
end Bloom.Dilate
