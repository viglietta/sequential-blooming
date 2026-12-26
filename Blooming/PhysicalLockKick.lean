import Blooming.PhysicalLockFrame

namespace Bloom.PhysicalLock.Frame
noncomputable section
open Spatial Scale Logic MachineGraph Reading
variable {n m : Nat} {A : Type} {t : Test m A} {d : Solid n} {x : Pose n} {i : Fin n}
  {s c : ℝ}

def curve (a b r v : ℝ) := 2*v*(a+v*b)/(1+v^2*r)
def kick (a b r δ : ℝ) := (1-r+δ*r)*a + (2-δ)*b

theorem difference (a b r δ : ℝ) (u : 0 ≤ r) :
    curve a b r 1 - curve a b r (1-δ) =
    2*δ*kick a b r δ / ((1+r)*(1+(1-δ)^2*r)) := by
  have e : 0 < 1+r := by linarith
  have v := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg (1-δ)) u)
  unfold curve kick
  rw [one_pow,one_mul]
  field_simp
  ring

variable (f : Frame d x i)

def linear := -f.gain * dot f.N (cross (d.hinge i).w (f.p-(d.hinge i).origin))
def quadratic := f.gain * dot f.N
  (cross (d.hinge i).w (cross (d.hinge i).w (f.p-(d.hinge i).origin)))
def constant := f.gain * (dot f.N (f.p - f.R 0) - d.offset f.b)

theorem formula (w : Time) :
    f.gap w = f.constant + curve f.linear f.quadratic (Spatial.sq (d.hinge i).w) (opening x i w) := by
  rw [f.gap_formula]
  simp only [constant,linear,quadratic,Hinge.act,turn,denom,curve,Solid.dot_diff,
    Corner.plus,Corner.mul,neg_sq]
  ring

theorem loss (start : x i = true) (w : Time) :
    f.gap time.start - f.gap w =
      2*w.val*kick f.linear f.quadratic (Spatial.sq (d.hinge i).w) w.val /
      ((1+Spatial.sq (d.hinge i).w)*(1+(1-w.val)^2*Spatial.sq (d.hinge i).w)) := by
  have open₀ : opening x i time.start = 1 := by
    simp only [opening,Clock.sweep,ite_true,start,time,sub_zero]
  have o : opening x i w = 1-w.val := by
    simp only [opening,Clock.sweep,ite_true,start,time]
  rw [f.formula,f.formula,open₀,o,add_sub_add_left_eq_sub]
  exact difference _ _ _ _ (nonneg _)

def Adequate (w : Time) (s : ℝ) :=
  let r := Spatial.sq (d.hinge i).w
  3*kappa s*((1+r)*(1+(1-w.val)^2*r)) ≤
    2*w.val*kick f.linear f.quadratic r w.val

theorem decline (start : x i = true) {w : Time} (good : f.Adequate w s) :
    f.gap w ≤ f.gap time.start - 3*kappa s := by
  apply le_sub_comm.mp
  rw [f.loss start w]
  have h : 0 ≤ Spatial.sq (d.hinge i).w := nonneg _
  exact (le_div_iff₀ (by positivity)).mpr good

theorem obstruct (b : Logic.State m A) (start : x i = true)
    (measure : |f.gap time.start - eps s * (ideal t .ordinary b).left| ≤ kappa s)
    {w : Time} (good : f.Adequate w s) (cover : Lower d (time.sweep x i w) (f.gap w))
    (tiny : Small (scaleBudget t:ℝ) c s) (input : d.Input) : ¬ d.motion.Weak x i :=
  Reclose.blocks (b:=b)
    ⟨f.gap w,f.gap time.start,⟨w,cover⟩,measure,f.decline start good⟩ tiny input

end
end Bloom.PhysicalLock.Frame
