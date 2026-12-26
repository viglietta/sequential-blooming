import Blooming.PanelMotionArrival
import Blooming.AngularSmallSenseApproach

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
namespace Motion
open Release (carried delta)
open Swivel (pole speed drive feed)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

open Spatial.Solid (put)
open Finish.Chain (idxP idxR R P Order)
open Pattern (number)
variable {x : Sample} {s : Fin (dim x) → Time}

open Contact (remains signedA)

variable (g : Trend ℱ c X truth) {u : ∀ i, Fin (dim (X i)) → Time}
variable (w : ∀ i, Working (X i) (u i))
include g w in
theorem approach : ∀ᶠ i in ℱ, Guarded (X i) (u i) (c i) := by
  have a : ∀ᶠ i in ℱ, ∀ k ∈ (23 :: remains), Contact.Four (X i) (u i) →
      ∀ t : Time, signedA (X i) (run (X i) (u i) t) k < 0 :=
    Realize.members _ _ fun _ e => swing g w e
  obtain ⟨_,_,ctrl⟩ := Swivel.control g
  filter_upwards [ctrl,g.approach22 w,space22 g w,a,upper g w,g.separated w]
    with i m gap p r y d h t f l e k
  have b := d h.1
  rcases k with k|k
  · apply Contact.low_safe _ f l e k
    intro j v
    rcases Contact.edges j v with rfl|rfl|z
    · have q := approach_gap (w i) m.order t 22
      have lim := gap m.fine _ (span m t).1
      have e := q.trans_le lim
      linarith only [e,p h]
    · exact r 23 List.mem_cons_self b t
    exact r j (List.mem_cons_of_mem _ z) b t
  obtain ⟨_,_,z⟩ := y b
  exact Contact.high_safe (z t) (high (w i) t) f l e k

theorem arrival : Forge.Stable Forge.ArrivalTips := by
  intro c X v
  let β := fun i => {u : Fin (dim (X i)) → Time // Working (X i) u}
  let z : ∀ i, β i := fun i =>
    ⟨_, Working.push (X i) (Forge.chosen (X i).input) .z time.finish⟩
  have h := Contact.throughout (ℱ:=atTop) z (fun i s => Guarded (X i) s.val (c i))
    (fun u => approach v (u:=fun i => (u i).val) (fun i => (u i).property))
  exact h.mono fun i r => both (v.pos i) (fun u b => r ⟨u,b⟩)

end Motion
end
end Bloom.Plan.MeshCert.Accuracy
