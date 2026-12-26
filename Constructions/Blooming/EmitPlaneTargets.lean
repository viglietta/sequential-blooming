import Blooming.EmitPlaneTriangle

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast)
noncomputable section

open Reference (Valid measured_fast)
open ConvexUnfolding.SectionC.SourceRounding (floorSqrt)

def eOne := axis F y E0
def cZero : X := -(Cert.V.dot L eOne - m*Cert.V.dot F eOne -
    (Cert.V.dot L baseB - m*Cert.V.dot F baseB)) / Cert.V.dot Y eOne
def kD : X := Cert.V.dot L normal - m*Cert.V.dot F normal
def kS : X := kD + cZero*Cert.V.dot Y normal
def accel : X := Cert.V.dot normal (trim D4) - Cert.V.dot F normal*Cert.V.dot F (trim D4)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem cZero_ok : Valid cZero := by unfold Valid; decide +kernel
theorem kD_ok : Valid kD := by unfold Valid; decide +kernel
theorem kS_ok : Valid kS := by unfold Valid; decide +kernel
theorem accel_ok : Valid accel := by unfold Valid; decide +kernel

def upper (v : Fixed) := -(11/10:ℚ) * (Logic.M (register v):ℚ) *
  (Compact.selector v.G v.a v.b).val - (register v).T

def du (v : Fixed) := upper v + 1/8
def dl (v : Fixed) := upper v - (6/5:ℚ)*(Logic.M (register v):ℚ) - Logic.K (register v) - 1/8
def gap (v : Fixed) := (Logic.M (register v):ℚ) + Logic.K (register v) + 1/4

def gStar (c : ℚ) (v : Fixed) :=
  step c v ^ 4 * Reference.measured kD_ok (digits c v) * du v

def qStar (c : ℚ) (v : Fixed) :=
  step c v ^ 4 * (Reference.measured kS_ok (digits c v) * dl v -
    Reference.measured kD_ok (digits c v) * du v) / Reference.measured cZero_ok (digits c v)

def velocity (c : ℚ) (v : Fixed) :=
  floorSqrt (2 * Reference.measured accel_ok (digits c v) * step c v ^ 4 * gap v) (digits c v)

theorem upper_time : Q encode upper :=
  (((Q.const (-(11/10))).mul magnitude).mul (from_unary selector_time)).sub threshold_time

theorem du_time : Q encode du := upper_time.add (Q.const _)
theorem dl_time : Q encode dl :=
  ((upper_time.sub ((Q.const (6/5)).mul magnitude)).sub total_time).sub (Q.const _)
theorem gap_time : Q encode gap := (magnitude.add total_time).add (Q.const _)

theorem g_time (c : ℚ) : Q encode (gStar c) :=
  ((power (step_time c) 4).mul (measured_fast kD_ok (digits_time c))).mul du_time

theorem q_time (c : ℚ) : Q encode (qStar c) :=
  quotient ((power (step_time c) 4).mul (((measured_fast kS_ok (digits_time c)).mul dl_time).sub
    ((measured_fast kD_ok (digits_time c)).mul du_time)))
    (measured_fast cZero_ok (digits_time c))

theorem velocity_time (c : ℚ) : Q encode (velocity c) :=
  ((((Q.const 2).mul (measured_fast accel_ok (digits_time c))).mul
    (power (step_time c) 4)).mul gap_time).root (digits_time c)

end
end Bloom.Plan.EmitPlane.Instrument.Forge
