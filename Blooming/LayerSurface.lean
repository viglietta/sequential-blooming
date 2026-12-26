import Blooming.LayerPair
import Blooming.JobDataPath

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → Job} {f g : ∀ x, Face (j x).n} {m : Mode}

theorem readPathOK (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Access w j g :=
  ⟨hj,Job.pathSize hj hg,fun e p _ hi => Job.pathAt (hj.via e p) (hg.via e p) hi⟩

theorem touchBit (m : Mode) (a : Idx w f) (b : Idx w g) :
    Bit w (fun x => decide (m = .weak ∧ f x ≠ g x)) := by
  cases m
  · simpa using (Bit.const (w:=w) false)
  · apply Fast.change (chooseBit (same a b) (Bit.const false) (Bit.const true))
    intro x
    by_cases e : f x = g x <;> simp [e]

def side (j : Job) (m : Mode) (f : Face j.n) :=
  surface j.d.packet m f (localPoint j.d.packet j.s j.i f)

theorem panel (m : Mode) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    TableOK w (fun x => side (j x) m (f x)) := by
  have p := (readPathOK hj hf).pull
  have a := Line.plainOK (Bit.const false) ((Aff.of (Poly.fixed 0)).minus (gapOK hj p hf))
  unfold side surface
  apply TableOK.append (TableOK.one a)
  have n := (Job.size hj).add (Len.const 1)
  refine ⟨n.change (fun _ => by simp),?_⟩
  intro k hk
  let g (x : X) : Face (j x).n := ⟨k x % ((j x).n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hg : Idx w g := remainder hk n
  refine ⟨_,Line.plainOK (touchBit m hg hf) (gapOK hj p hg),?_⟩
  intro x hx
  simp only [List.length_map,List.length_finRange] at hx
  rw [List.getElem_map,List.getElem_finRange]
  have e : g x = ⟨k x,hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)
  rw [e]
  rfl

end
end Bloom.Search.RealSpace.Radical.Layer
