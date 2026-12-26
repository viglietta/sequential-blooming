import Blooming.EmitPlaneSignals
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

open Cert (Expr realRoot)

def angles : Code → Cert.Box
  | .eta => between (-1) 1 25
  | .p => between 40049996501 40049996503 38
  | .r => between 15132745950420 15132745950423 38
  | .taper => between 1081190375442 1081190375444 38
  | j => zone j

def aux (x : RPoint) (p : ℕ) (q : ℚ) : Input
  | .u => x .u
  | .eta => q
  | .p => x .y
  | .r => Blend.axisMag p
  | .taper => x .h
  | .rs => invMag 842805 p
  | .ds => invMag (842805 * base (x .u)) p
  | .ss => invMag (base (x .u)) p
  | .cs => invMag 19395369 p
  | .cot => 7873475/10^7
  | .alpha => 2284/1000
  | .px => 94559290919009/10^14
  | .py => 26210190274196/10^14
  | .pz => -19276058380404/10^14
  | .axial => 90228048719583/10^11
  | _ => 0

def turn (y : E) :=
  let a := k .cs * ((1-y*y)*(81*k .r)+8460*y)
  a/(a+2*y)

def bend : E := (k .p + k .eta) / (1 - k .p*k .eta)
def cosE := k .cs * (k .ss * (2151293580*k .u - 349116642))
def sinE := k .cs * (k .ds * (983047752000*k .u))
def fullE := sinE/(1-cosE)
def halfE := (fullE-k .taper)/(1+fullE*k .taper)
def cotE := (1-halfE*halfE)/(2*halfE)

def fits (j : Code) (e : E) :=
  let z := Expr.box angles e
  z.ok && decide ((zone j).lo ≤ z.val.lo ∧ z.val.hi ≤ (zone j).hi)

theorem fits_sound {a : Input} (h : Cert.Brackets angles a)
    {j : Code} {e : E} (g : fits j e = true) : Fit j (read a e) := by
  unfold fits at g
  obtain ⟨ok,b⟩ := Bool.and_eq_true _ _ |>.mp g
  obtain ⟨u,v⟩ := of_decide_eq_true b
  obtain ⟨l,r⟩ := Expr.sound realRoot h e ok
  exact ⟨(Int.cast_le.mpr u).trans l,r.trans (Int.cast_le.mpr v)⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem turn_fits {a : Input} (h : Cert.Brackets angles a) :
    Fit .p (read a (turn bend)) ∧ Fit .r (read a (turn (k .p))) ∧
    Fit .cot (read a cotE) ∧ Fit .alpha (read a (cotE-beta)) :=
  ⟨fits_sound h (by decide +kernel),fits_sound h (by decide +kernel),
    fits_sound h (by decide +kernel),fits_sound h (by decide +kernel)⟩

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
