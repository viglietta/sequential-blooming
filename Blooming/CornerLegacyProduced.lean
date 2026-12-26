import Blooming.CornerLegacyCheck
import Blooming.CornerLegacySplit
import Blooming.CornerLegacyDivide
import Blooming.CornerLegacyInterface

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane Filter Topology
open Cert.Ref (bounds plane Plane node O base)
open Cert.Ref.Panel (relative U pt eval)
open Cert (realRoot)
open Realize (arm tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past

open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (transport_add transport_smul transport_sub)
variable {k : Fin 30}

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

local macro "incident_here" : tactic => `(tactic|
  (intro; simp [nodeFace,core,Pattern.fixed,corners,Pattern.label,Pattern.H,I,W]))

local macro "inc" : term => `(by incident_here)

theorem Limits.produced (s : Limits ℱ X v)
    (tipE : Carries ℱ X v 6 endPlane) (tipA : Carries ℱ X v 22 probePlane)
    (tipC : Carries ℱ X v 23 probePlane) (i : Fin 24) :
    Generated ℱ X v ⟨i.val,by omega⟩ i.val := by
  fin_cases i
  · exact ⟨carriesH inc, carriesB inc, carriesa inc⟩
  · exact ⟨s.E inc, carriesB inc, carriesa inc⟩
  · exact ⟨carriesH inc, s.P (.inl rfl) inc, carriesA inc⟩
  · exact ⟨s.G inc, carriesa inc, carriesC inc⟩
  · exact ⟨carriesH inc, carriesa inc, s.W inc⟩
  · exact ⟨carriesH inc, s.P (.inl rfl) inc, carriesZ inc⟩
  · exact ⟨carriesC inc, s.W inc, tipE⟩
  · exact ⟨carriesH inc, carriesA inc, carriesb inc⟩
  · exact ⟨carriesA inc, carriesb inc, carriesB inc⟩
  · exact ⟨carriesH inc, carriesB inc, carriesD inc⟩
  · exact ⟨carriesB inc, carriesb inc, carriesD inc⟩
  · exact ⟨carriesH inc, carriesb inc, carriesd inc⟩
  · exact ⟨carriesH inc, carriesD inc, carriesd inc⟩
  · exact ⟨carriesb inc, carriesD inc, carriesd inc⟩
  · exact ⟨carriesH inc, s.Q inc, carriesZ inc⟩
  · exact ⟨carriesC inc, s.I15, carriesZ inc⟩
  · exact ⟨carriesC inc, s.P (j:=.R) (.inr rfl) inc, carriesZ inc⟩
  · exact ⟨carriesC inc, s.P (j:=.R) (.inr rfl) inc, carriesA inc⟩
  · exact ⟨carriesA inc, carriesRidge inc inc, carriesB inc⟩
  · exact ⟨carriesA inc, carriesS inc inc, carriesRidge inc inc⟩
  · exact ⟨carriesA inc, carriesS inc inc, carriesC inc⟩
  · exact ⟨s.E inc, carriesT inc inc, carriesa inc⟩
  · exact ⟨s.W inc, carriesa inc, tipA⟩
  · exact ⟨carriesC inc, carriesa inc, tipC⟩

theorem Limits.extra (s : Limits ℱ X v) : Generated ℱ X v 24 17 :=
  ⟨s.C24,s.P (j:=.R) (.inr rfl) inc,carriesA inc⟩

end Past
end
end Bloom.Plan.MeshCert
