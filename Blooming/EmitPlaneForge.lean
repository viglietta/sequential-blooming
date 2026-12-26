import Blooming.EmitPlaneSolver
import Blooming.EmitPlaneVary
import Blooming.AngularSmallMixLegacy

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

def tiny : Cert.Box := ⟨-1000000,1000000⟩
def safe (s : Settings) : Settings := fun i => Reference.clamp tiny (s i)

theorem valid (s : Settings) : Admissible (safe s) := by
  intro i
  have q := (Reference.clamp_ok (k:=tiny) (v:=0) (s i)
    (by norm_num [tiny,Cert.Box.Holds])).1
  rw [← abs_of_pos scale_pos,← abs_mul,abs_le]
  simpa [safe,tiny,Cert.Box.Holds] using q

theorem safe_eq {s : Settings} (h : Admissible s) : safe s = s := by
  funext i
  have u := h i
  rw [← abs_of_pos scale_pos,← abs_mul,abs_le] at u
  have g := (Reference.clamp_ok (k:=tiny) (v:=(s i:ℝ)) (s i)
    (by simpa [tiny,Cert.Box.Holds] using u)).2
  simpa [safe,sub_eq_zero] using g

def point (c : ℚ) (v : Fixed) (s : Settings) :=
  Correct.solution (safe s) (digits c v)

theorem inside (c : ℚ) (v : Fixed) (s : Settings) : cast (point c v s) ∈ region :=
  Correct.solution_inside (valid s) _

def rawProbe (m : ℕ) (x : RPoint) : Target.PointQ :=
  (sample Reference.nx m x,sample Reference.ny m x,sample Reference.nz m x)

def parameters (m : ℕ) (x : RPoint) : Setup :=
  ⟨x .u,0,0,0,0,rawProbe m x,sample Reference.position_ok m x,Reference.triangle m⟩

def settings (c : ℚ) (v : Fixed) (s : Settings) : Setup :=
  let x := point c v s
  Blend.fit c v (parameters (digits c v) x) (x .y) (x .h)

def seed (c : ℚ) (v : Fixed) (s : Settings) := build c v (settings c v s)

set_option maxHeartbeats 2000000
theorem quick {s : Fixed → Settings} (c : ℚ)
    (f : ∀ i, Q encode (fun v => s v i)) :
    Quick (fun v => settings c v (s v)) := by
  have p := digits_time c
  let x (v : Fixed) := point c v (s v)
  have a : ∀ i, Q encode (fun v => x v i) :=
    Correct.solution_fast (s:=fun v => safe (s v)) (fun i => Reference.clamp_fast tiny (f i))
      (fun v => valid (s v)) p
  refine Blend.fast_setup (d:=fun v => parameters (digits c v) (x v))
    (y:=fun v => x v .y) (h:=fun v => x v .h) c (a .u) (a .y) (a .h) ?_ ?_ ?_
  · exact ⟨Reference.sample_fast (a:=x) Reference.nx p a,
      Reference.sample_fast (a:=x) Reference.ny p a,Reference.sample_fast (a:=x) Reference.nz p a⟩
  · exact Reference.sample_fast (a:=x) Reference.position_ok p a
  exact Reference.triangle_time p

theorem range (c : ℚ) (v : Fixed) (s : Settings) : Range (settings c v s) := by
  let x := point c v s
  have b := inside c v s
  have u : Near (x .u) := by
    have h := b Param.u
    norm_num [Cert.Box.Holds,bounds,centerTick,Cert.grid,Reference.cast] at h
    unfold Near x
    constructor <;> linarith only [h]
  exact Blend.valid (d:=parameters (digits c v) x) c v (x .y) u
    (angle_box (v:=cast x) b (by simp [Reference.cast,x])) (Reference.triangle_ok _)

theorem profile {c : ℚ} (h : 0 < c) (l : c ≤ 1/4096) (v : Fixed) (s : Settings) :
    Profile v (seed c v s) := (range c v s).fan h l v

theorem split {c : ℚ} (h : 0 < c) (l : c ≤ 1/4096) (v : Fixed) (s : Settings) :
    MeshCert.Probe.splitTest (seed c v s) = true :=
  Blend.split h l v (parameters (digits c v) (point c v s))
    (Blend.band (x:=cast (point c v s)) (inside c v s) (by simp [Reference.cast])) _

end
end Bloom.Plan.EmitPlane.Instrument.Forge
