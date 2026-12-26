import Blooming.EmitPlaneIntervals
import Blooming.EmitPlaneLimit

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

def row (c : ℚ) (v : Fixed) (i : Fin (size v)) :=
  ridge c (Reference.triangle (digits c v)) ⟨v,i⟩

def total (c : ℚ) (v : Fixed) (f : Ridge → ℚ) :=
  ((List.finRange (size v)).map (fun i => f (row c v i))).sum

def command (c : ℚ) (v : Fixed) : Settings
  | .r => -(total c v fun z => z.mass*z.slope) - step c v ^ 3
  | .d => total c v Ridge.mass
  | .offset => (total c v fun z => z.mass*z.start*z.slope) + step c v ^ 3 * 830
  | .low => lowCap c v
  | .ordinate => qStar c v
  | .excess => gStar c v
  | .velocity => velocity c v

def output (c : ℚ) (v : Fixed) := seed c v (command c v)

theorem row_time (c : ℚ) :
    RidgeFast input (fun t => row c t.1 t.2) :=
  ridge_fast (p:=fun v => Reference.triangle (digits c v)) c (Reference.triangle_time (digits_time c))

theorem total_fast (c : ℚ) (f : Ridge → ℚ)
    (a : Q input (fun t => f (row c t.1 t.2))) : Q encode (fun v => total c v f) :=
  sum_rat (n:=size) (a:=fun v i => f (row c v i)) data_time a

theorem command_fast (c : ℚ) (i : Correct.Knob) : Q encode (fun v => command c v i) := by
  have a := row_time c
  have k := power (step_time c) 3
  cases i with
  | r => exact (total_fast c (fun z => z.mass*z.slope) (a.mass.mul a.slope)).neg.sub k
  | d => exact total_fast c Ridge.mass a.mass
  | offset =>
    exact (total_fast c (fun z => z.mass*z.start*z.slope)
      ((a.mass.mul a.start).mul a.slope)).add (k.mul (Q.const 830))
  | low => exact low_time c
  | ordinate => exact q_time c
  | excess => exact g_time c
  | velocity => exact velocity_time c

theorem output_quick (c : ℚ) : Quick (fun v => settings c v (command c v)) :=
  quick (s:=command c) c (command_fast c)

theorem output_fast (c : ℚ) : SeedFast encode (output c) :=
  (output_quick c).seed c

theorem output_profile {c : ℚ} (h : 0 < c) (l : c ≤ 1/4096) (v : Fixed) :
    Profile v (output c v) := profile h l v _

theorem output_split {c : ℚ} (h : 0 < c) (l : c ≤ 1/4096) (v : Fixed) :
    MeshCert.Probe.splitTest (output c v) = true := split h l v _

theorem finish (c : ℚ)
    (h : ∀ i : Bridge.NCLWord.Input, Nonempty (Physical (fixed i) (output c (fixed i)).planes)) :
    Angular.Goal ∧ Target.Goal :=
  Instrument.complete (output_quick c) c h

end
end Bloom.Plan.EmitPlane.Instrument.Forge
