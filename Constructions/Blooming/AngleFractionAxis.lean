import Blooming.AngleFractionBound
import Blooming.Solid

namespace Bloom.AngleFraction
noncomputable section
open Real Spatial
variable {n : Nat} {d : Solid n} {w : V} {t s r : ℝ}

def tangent (h : Hinge) : ℝ := √(Spatial.sq h.w)
def direction (h : Hinge) := (tangent h)⁻¹ • h.w
def angle (h : Hinge) := 2 * arctan (tangent h)
def rodrigues (v : V) (θ : ℝ) (x : V) :=
  x + sin θ • cross v x + (1-cos θ) • cross v (cross v x)
def atAngle (h : Hinge) (r : ℝ) (p : V) :=
  h.origin + rodrigues (direction h) (r*angle h) (p-h.origin)

theorem square (h : Hinge) : tangent h ^ 2 = Spatial.sq h.w :=
  Real.sq_sqrt (Spatial.nonneg _)

theorem positive (I : d.Input) (j : Fin n) : 0 < tangent (d.hinge j) := by
  have ne : d.tree.parent j ≠ j.succ := by
    intro e
    have a := d.tree.step j
    rw [e] at a
    have := congrArg List.length a
    simp at this
  have bad : (d.hinge j).w ≠ 0 := by
    intro h
    have m : turn (d.hinge j).w 1 (d.plane j.succ) = d.plane (d.tree.parent j) :=
      Spatial.normal (d.unit _) (d.unit _) (d.adjacent _)
    rw [Spatial.axis _ _ (by rw [h];simp [cross])] at m
    obtain ⟨x,hx⟩ := I.facets j.succ
    have p := d.child j
    rw [m,d.parent] at p
    have bad := hx.2 _ ne
    rw [p,← m,hx.1.2] at bad
    exact (lt_irrefl _ bad)
  apply Real.sqrt_pos.mpr
  exact (Spatial.nonneg _).lt_of_ne fun e => bad (Spatial.sq_zero e.symm)

theorem unit {h : Hinge} (p : 0 < tangent h) : Spatial.sq (direction h) = 1 := by
  have m (x : V) (c : ℝ) : Spatial.sq (c • x) = c^2*Spatial.sq x := by
    simp [Spatial.sq,dot];ring
  rw [direction,m,← square h]
  field_simp

theorem angle_range {h : Hinge} (p : 0 < tangent h) : 0 < angle h ∧ angle h < π := by
  unfold angle
  constructor <;> linarith [arctan_pos.mpr p,arctan_lt_pi_div_two (tangent h)]

theorem half (x : ℝ) :
    sin (2*arctan x) = 2*x/(1+x^2) ∧ 1-cos (2*arctan x) = 2*x^2/(1+x^2) := by
  have a : sin (arctan x) = x*cos (arctan x) := by
    rw [← div_eq_iff (cos_arctan_pos x).ne',← tan_eq_sin_div_cos,tan_arctan]
  constructor
  · rw [sin_two_mul,a,show 2*(x*cos (arctan x))*cos (arctan x) =
        2*x*cos (arctan x)^2 by ring,cos_sq_arctan]
    ring
  · rw [cos_two_mul_eq_one_sub,sin_sq_arctan];ring

theorem cross_left (r : ℝ) (x y : V) : cross (r • x) y = r • cross x y := by
  ext <;> simp [cross] <;> ring

theorem rotation {h : Hinge} (p : 0 < tangent h) (s : ℝ) (x : V) :
    h.act s x = atAngle h (fraction (tangent h) s) x := by
  have theta : fraction (tangent h) s * angle h = 2*arctan (s*tangent h) := by
    have a := (arctan_pos.mpr p).ne'
    unfold fraction angle
    field_simp
  obtain ⟨e,f⟩ := half (s*tangent h)
  have k : denom h.w s = 1+(s*tangent h)^2 := by
    rw [denom,mul_pow,square]
  have l : 2*s/denom h.w s = sin (2*arctan (s*tangent h)) * (tangent h)⁻¹ := by
    rw [e,k];field_simp
  have u : 2*s^2/denom h.w s =
      (1-cos (2*arctan (s*tangent h))) * ((tangent h)⁻¹ * (tangent h)⁻¹) := by
    rw [f,k];field_simp
  rw [Hinge.act,turn,atAngle,theta,rodrigues,direction,l,u]
  simp only [cross_left,cross_smul,smul_smul]

theorem exact_stop {h : Hinge} (p : 0 < tangent h) (l : 0 ≤ r) (u : r ≤ 1) (x : V) :
    h.act (parameter (tangent h) r) x = atAngle h r x := by
  rw [rotation p,fraction_parameter p l u]

end
end Bloom.AngleFraction
