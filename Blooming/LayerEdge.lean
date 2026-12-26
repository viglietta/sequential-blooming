import Blooming.LayerSurface
import Blooming.BitMachineBoolean

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → Job} {f g : ∀ x, Face (j x).n} {m : Mode}

theorem bounded {n : X → Nat} {p : Mark n → Prop} (h : Len w n)
    (u : Can (more w n) p) : Can w (fun x => ∃ i, p ⟨x,i⟩) :=
  Can.any (tag:=fun _ i => rep i.val) (Compact.Emit.run h (idx w n)) u

theorem enabled {p q : X → Prop} (a : Can w p)
    (b : Can (fun x : {t // p t} => w x.val) (fun x => q x.val))
    (e : ∀ x, q x → p x) : Can w q := by
  obtain ⟨L,l,z⟩ := b
  have s : Can w (fun x => L (w x)) := ⟨L,l,fun _ => Iff.rfl⟩
  refine (a.and s).change (fun x => ⟨fun h => ?_,fun h => ?_⟩)
  · exact (z ⟨x,h.1⟩).mp h.2
  exact ⟨e x h,(z ⟨x,e x h⟩).mpr h⟩

theorem belongs (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Can w (fun x => (j x).i ∈ itinerary (j x) (g x)) := by
  let n x := (itinerary (j x) (g x)).length
  have positions := Job.pathAt (j:=fun p : Mark n => j p.1) (g:=fun p => g p.1)
    (i:=fun p => p.2) (hj.lift n) (hg.lift n) (idx w n)
  have matchBit := same positions (Job.index (hj.lift n))
  apply (bounded (Job.pathSize hj hg) (Can.bit matchBit)).change
  intro x
  simp only [decide_eq_true_eq]
  exact List.mem_iff_get.symm

theorem limited (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) (hg : Idx w g) :
    Can w (fun x => cost (j x).d.packet (j x).i (f x) +
      cost (j x).d.packet (j x).i (g x) ≤ 2) := by
  apply ((belongs hj hf).and (belongs hj hg)).not.change
  intro x
  by_cases a : (j x).i ∈ (j x).d.packet.tree.path (f x) <;>
    by_cases b : (j x).i ∈ (j x).d.packet.tree.path (g x) <;>
    simp [cost,itinerary,a,b]

end
end Bloom.Search.RealSpace.Radical.Layer
