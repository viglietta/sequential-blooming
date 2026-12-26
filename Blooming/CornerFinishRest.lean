import Blooming.CornerFinishDispatch
import Blooming.CornerFinishBlockP
import Blooming.CornerFinishBlockT
import Blooming.CornerFinishBlockD
import Blooming.CornerFinishBlockA
import Blooming.CornerFinishBlockG
import Blooming.CornerFinishFinalA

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

namespace PostP

def todo : List Key := [(some .P,some .A),
  (some .P,some .Z),
  (some .C,none),
  (some .C,some .A),
  (some .C,some .Z),
  (some .R,none),
  (some .R,some .A),
  (some .R,some .Z)]
theorem left : residual hints .P = todo := by decide +kernel

theorem ready (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, (∀ k ∈ todo, Separate (X i) state .P k) → Clear (X i) state .P := by
  have t := discharge h box verified (by decide) (by decide)
  simp only [Obligations,left] at t
  exact t

end PostP

namespace PostT

def todo : List Key := [(some .T,some .Q)]
theorem left : residual hints .T = todo := by decide +kernel

theorem ready (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, (∀ k ∈ todo, Separate (X i) state .T k) → Clear (X i) state .T := by
  have t := discharge h box verified (by decide) (by decide)
  simp only [Obligations,left] at t
  exact t

end PostT

namespace PostD

def todo : List Key := [(some .D,some .B),
  (some .d,none)]
theorem left : residual hints .D = todo := by decide +kernel

theorem ready (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, (∀ k ∈ todo, Separate (X i) state .D k) → Clear (X i) state .D := by
  have t := discharge h box verified (by decide) (by decide)
  simp only [Obligations,left] at t
  exact t

end PostD

namespace PostA

def todo : List Key := [(some .A,some .P),
  (some .A,some .C),
  (some .A,some .R),
  (some .a,none),
  (some .a,some .B)]
theorem left : residual hints .A = todo := by decide +kernel

theorem ready (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, (∀ k ∈ todo, Separate (X i) state .A k) → Clear (X i) state .A := by
  have t := discharge h box verified (by decide) (by decide)
  simp only [Obligations,left] at t
  exact t

end PostA

namespace PostG

def todo : List Key := []
theorem left : residual hints .G = todo := by decide +kernel

theorem ready (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Clear (X i) state .G := by
  have t := discharge h box verified (by decide) (by decide)
  filter_upwards [t] with i g
  exact g (by simp [Obligations,left,todo])

end PostG

namespace PostL

def todo : List Key := []
theorem left : residual hints .a = todo := by decide +kernel

theorem ready (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Clear (X i) state .a := by
  have t := discharge h box verified (by decide) (by decide)
  filter_upwards [t] with i g
  exact g (by simp [Obligations,left,todo])

end PostL

end Finish
end
end Bloom.Plan.MeshCert
