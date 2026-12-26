import Blooming.CornerApproachDispatch
import Blooming.CornerApproachCBands
import Blooming.CornerExitRBands
import Blooming.CornerExitVBands

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Transit
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768

def closeC : Code.Cut := ⟨-10000000000,-3116974288,-10000000000,-10398014068159⟩
def closeR : Code.Cut := ⟨-10000000000,-3273884386,-10000000000,-10404345266766⟩
def closeV : Code.Cut := ⟨-1867380487,-1429418935,-10000000000,-8904728191252⟩
def shortZ : Code.Cut := ⟨10000000000,10000000000,10000000000,777306⟩
def longZ : Code.Cut := ⟨10000000000,10000000000,10000000000,4922328109946⟩

def smallTest (c : Code.Cut) (σ : Trace.Settings) (j : Flag) :=
  partialCheck false c σ j .whole &&
    Code.check c.opposite σ j .whole (some .a) &&
    Code.check c.opposite σ j .whole (some .B)

theorem smallTests :
    smallTest closeC GateC.state .C = true ∧ smallTest closeR GateR.state .R = true ∧
      smallTest closeV GateV.state .V = true := by decide +kernel

theorem extra :
    Code.check closeV.opposite GateV.state .V .whole (some .T) = true ∧
    partialCheck false shortZ GateV.state .V .whole = true ∧
    Code.check shortZ.opposite GateV.state .V .whole (some .Z) = true ∧
    partialCheck true longZ GateV.state .V .whole = true ∧
    Code.check longZ.opposite GateV.state .V .whole (some .Z) = true := by decide +kernel

theorem short (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) {c : Code.Cut}
    (e : j ≠ .guard) (m : j ∈ steps (some .Q)) (g : smallTest c σ j = true) :
    ∀ᶠ i in ℱ, Short (X i) σ j := by
  simp only [smallTest,Bool.and_eq_true] at g
  exact (partialPair h box e m g.1.1 g.1.2).and (partialPair h box e m g.1.1 g.2)

def More (x : Sample) := PartialPair x GateV.state .V false (some .T) ∧
    PartialPair x GateV.state .V false (some .Z) ∧
    PartialPair x GateV.state .V true (some .Z)

theorem more (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, More (X i) := by
  have g := smallTests.2.2
  simp only [smallTest,Bool.and_eq_true] at g
  obtain ⟨a,b,c,d,e⟩ := extra
  exact (partialPair h box (by decide) (by decide) g.1.1 a).and
    ((partialPair h box (by decide) (by decide) b c).and
    (partialPair h box (by decide) (by decide) d e))

end Transit
end Finish
end
end Bloom.Plan.MeshCert
