import Blooming.CornerFinishLaunch
import Blooming.CornerFinishT
import Blooming.CornerFinishA
import Blooming.CornerFinishDepth
import Blooming.PanelFlights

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

def Endgame (x : Sample) :=
  Route.Turns (register x.input) (body x).motion.Strict
    (Route.flatBits (register x.input)) Route.release Route.post

theorem finish (p : Clear x PostP.state .P) (t : PostT.ClearT x)
    (d : Clear x PostD.state .D) (a : Clear x PostA.state .A)
    (g : Clear x PostG.state .G) (l : Clear x PostL.state .a) : Endgame x := by
  have idP : Route.release = PostP.state := by funext i; cases i <;> rfl
  have idT : Trace.toggle PostP.state .P = PostT.state := by funext i; cases i <;> rfl
  have idD : Trace.toggle PostT.state .T = PostD.state := by funext i; cases i <;> rfl
  have idA : Trace.toggle PostD.state .D = PostA.state := by funext i; cases i <;> rfl
  have idG : Trace.toggle PostA.state .A = PostG.state := by funext i; cases i <;> rfl
  have idL : Trace.toggle PostG.state .G = PostL.state := by funext i; cases i <;> rfl
  simp only [Endgame,Route.post,Route.Turns,idP,idT,idD,idA,idG,idL]
  let b := Route.flatBits (register x.input)
  exact ⟨p.bits b,t,d.bits b,a.bits b,g.bits b,l.bits b,trivial⟩

end Finish

open Finish in
theorem Past.Limits.endgame (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, (∃ a : Panel.Strip (body (X i)), a.OpenSide) → Endgame (X i) := by
  filter_upwards [Chain.launch h box,PostT.clear h box,PostD.clear h box,PostA.clear h box,
    PostG.ready h box,PostL.ready h box] with i p t d a g l o
  exact finish p (t o) d a g l

end
end Bloom.Plan.MeshCert

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open MeshCert.Finish Spatial

theorem endgame : Uniform Endgame := by
  obtain ⟨b,p,q,t⟩ := lift_samples
    (fun x => (∃ a : Panel.Strip (body x), a.OpenSide) → Endgame x)
    (fun _ _ a h => h.endgame a)
  refine ⟨b,p,q,fun c pc lc x e => ?_⟩
  exact t c pc lc x e (launch pc (lc.trans (q.trans limit_le)) x e).2.1

end Bloom.Plan.EmitPlane.Instrument.Forge
