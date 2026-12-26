import Blooming.CornerLegacyProbe
import Blooming.CornerLegacyCap
import Blooming.CornerLegacyCheck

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

open Cert.Ref (On solved exact_at)
open Cert.Ref.Tangent (normal edge)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem lies (box : Cert.Brackets bounds v) (i : Fin 24) : Lies v i.val := by
  have e := exact_at realRoot box i.val i.isLt
  have q := good i
  have g (j : Nat) (a₀ : j ∈ Cert.Ref.cycle .a) (t₀ : j ∈ Cert.Ref.cycle .T) :
      On realRoot v probePlane (node j) := by
    have p := probe box a₀ t₀
    rw [relative,dot_minus] at p
    exact sub_eq_zero.mp p
  fin_cases i
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact ⟨e.1,e.2.1,rfl⟩
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact e
  · exact solved realRoot box _ _ _ q
  · exact solved realRoot box _ _ _ q
  · exact solved realRoot box _ _ _ q
  · exact solved realRoot box _ _ _ q
  · exact ⟨e.1,e.2.1,g 22 (by decide) (by decide)⟩
  · exact ⟨e.1,e.2.1,g 23 (by decide) (by decide)⟩

theorem Limits.tipE (s : Limits ℱ X v) : Carries ℱ X v 6 endPlane := by
  refine ⟨_,s.align.radial,?_⟩
  have t := s.axial
  rw [relative,dot_minus] at t
  exact t.congr' (Eventually.of_forall fun i => (cap_points (X i)).2.2.symm)

theorem Limits.tipA (s : Limits ℱ X v) : Carries ℱ X v 22 probePlane := by
  refine ⟨_,s.probe,?_⟩
  change Tendsto _ _ (𝓝 (dot (pt v normal) (pt v O) - dot (pt v normal) (pt v O)))
  rw [sub_self]
  exact s.lower.congr' (Eventually.of_forall fun i => (cap_points (X i)).1.symm)

theorem Limits.tipC (s : Limits ℱ X v) : Carries ℱ X v 23 probePlane := by
  refine ⟨_,s.probe,?_⟩
  change Tendsto _ _ (𝓝 (dot (pt v normal) (pt v O) - dot (pt v normal) (pt v O)))
  rw [sub_self]
  exact s.upper.congr' (Eventually.of_forall fun i => (cap_points (X i)).2.1.symm)

end Past
end
end Bloom.Plan.MeshCert
