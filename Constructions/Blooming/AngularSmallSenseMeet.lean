import Blooming.AngularSmallSenseExact
import Blooming.LowerPanel
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense
open EmitPlane
open Cert.Ref
open Cert.Ref.Panel (U pt eval)
open Tangent
namespace Still
open Trial (ev)
variable (x : Point)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def meet (a b c : V) (i j k : ℝ) :=
  (dot a (cross b c))⁻¹ • (i • cross b c + j • cross c a + k • cross a b)

theorem inter {a b c p : V} {i j k : ℝ} (nz : dot a (cross b c) ≠ 0)
    (ha : dot a p = i) (hb : dot b p = j) (hc : dot c p = k) :
    meet a b c i j k = p := by
  have g : dot a (cross b c) • p =
      dot a p • cross b c + dot b p • cross c a + dot c p • cross a b := by
    ext <;> simp [dot,cross] <;> ring
  rw [meet,←ha,←hb,←hc,←g,smul_smul,inv_mul_cancel₀ nz,one_smul]

theorem eval_meet (s : Correct.Settings) (a b c : Correct.Vec) (f g h : Correct.Ex) :
    ev s x (Correct.meet a b c f g h) =
    meet (ev s x a) (ev s x b) (ev s x c) (Correct.value s x f)
      (Correct.value s x g) (Correct.value s x h) := by
  have u (k : Correct.Ex) : Correct.value s x (1/k) = (Correct.value s x k)⁻¹ := by
    change ((1:Int):ℝ) / _ = _
    rw [Int.cast_one,one_div]
    rfl
  simp only [Correct.meet,Trial.scale,Trial.plus,Trial.vector,u,Trial.scalar,meet]

def seat : V := (25,-10,-2)
def ground : V := (0,-1,0)
def seatX : Pt := ⟨25,-10,-2⟩
def groundX : Pt := ⟨0,-1,0⟩

theorem fixed (s : Correct.Settings) :
    ev s x Correct.A = seat ∧ ev s x Correct.H = ground ∧
    pt x seatX = seat ∧ pt x groundX = ground ∧
    Correct.value s x 1440 = 1440 ∧ Correct.value s x 0 = 0 := by
  norm_num [seat,seatX,ground,groundX,ev,Correct.A,Correct.H,Correct.value,
    Spatial.vec,pt,Cert.Expr.eval,Cert.Expr.point]

theorem wall (s : Correct.Settings) :
    ev s x Correct.W =
    U x .c - (s .r:ℝ) • pt x edge - (s .d:ℝ) • cross (U x .c) (pt x edge) := by
  have minus (a b : Correct.Vec) : ev s x (a-b) = ev s x a - ev s x b := rfl
  simp only [Correct.W,Correct.S,Correct.R,Correct.D,minus,Trial.scale,Trial.knob,Trial.lifted,
    Panel.cross_pt,Panel.unit_pt,Panel.rawChild]

theorem line : dot seat (pt x D4) = 1440 ∧ dot ground (pt x D4) = 0 ∧
    dot seat (pt x E0) = 1440 ∧ dot (U x .c) (pt x D4) = 0 ∧ dot (U x .c) (pt x E0) = 0 := by
  have d : dot (U x .c) (pt x D4) = 0 := by
    rw [Panel.rawChild,Spatial.dir,dot_left,orthogonal,mul_zero]
  have e : dot (U x .c) (pt x E0) = 0 := by
    change dot (pt x (unit c.N)) _ = _
    rw [Panel.unit_pt,Panel.rawc,Spatial.dir,dot_left,dot_swap,dot_perp,mul_zero]
  refine ⟨?_,?_,?_,d,e⟩ <;> norm_num [seat,ground,pt,Spatial.vec,Cert.Expr.point,Cert.Expr.eval,
    D4,E0,Cert.Ref.u,dot]
  ring

end Still
end
end Bloom.Plan.MeshCert.Accuracy
