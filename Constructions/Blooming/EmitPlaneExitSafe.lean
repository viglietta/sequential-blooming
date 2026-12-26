import Blooming.EmitPlaneExitMarks
import Blooming.EmitPlaneUncritical

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Release
open Swivel (pole)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (A)
open Compact.Emit (register)
open Scale (eps nu)

open Realize.Skyline (TestPath)
open Realize (members tend_dot)
open Cert.Ref (Pt O)
open Contact (remains edgeScore)
open Pattern (W number)

variable (g : Trend ℱ c X truth) {s : ∀ i, Fin (dim (X i)) → Time}
variable (w : ∀ i, Working (X i) (s i))
include g
include w in
theorem during (t : α → Time) :
    ∀ᶠ i in ℱ, Protected (X i) (s i) →
      Tips (body (X i)) (run (X i) (s i) (t i)) := by
  have a : ∀ᶠ i in ℱ, ∀ k ∈ remains,
      Contact.signedA (X i) (run (X i) (s i) (t i)) k < 0 :=
    members remains _ (fun _ e => low t g w e)
  filter_upwards [a,reserve t g w] with i l r p y z hy hz
  obtain ⟨q,b,u⟩ := p.1 (t i)
  rcases hz with h|h
  · apply Contact.low_safe _ y z hy h
    intro k m
    rcases Contact.edges k m with rfl|rfl|e
    · exact q
    · exact b
    exact l k e
  exact Contact.high_safe (elevated r u) (high (w i) _) y z hy h

theorem clear : ∀ᶠ i in ℱ, Forge.ExitTips (X i) := by
  unfold Forge.ExitTips
  apply Contact.throughout (fun i => Forge.chosen (X i).input)
  intro y
  let s := fun i => time.rest (Route.set (register (X i).input) Route.work (y i))
  have v : ∀ i, Working (X i) (s i) := fun i => (initial (X i) (y i)).1
  have b := Contact.throughout (ℱ:=ℱ) (fun _ => time.finish)
    (fun i t => Protected (X i) (s i) → Tips (body (X i)) (run (X i) (s i) t))
    (fun t => during g v t)
  filter_upwards [b,all_safe g] with i j h u t _
  exact j t (h (y i) u)

omit g in
theorem exit_tips : Forge.Stable Forge.ExitTips := fun g => clear g
end Release
end
end Bloom.Plan.MeshCert.Accuracy
