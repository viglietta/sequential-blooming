import Blooming.LayerCells
import Blooming.JobData

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → Job} {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

theorem same {n : X → Nat} {u v : ∀ x, Fin (n x)} (a : Idx w u) (b : Idx w v) :
    Bit w (fun x => decide (u x = v x)) := a.eq b

theorem pinOK (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    DirOK w (fun x => pinCode (j x).d.packet.data (f x)) :=
  ⟨.rat (Job.pin hj hf 0),.rat (Job.pin hj hf 1),.rat (Job.pin hj hf 2)⟩

theorem normalOK (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    DirOK w (fun x => normalCode (j x).d.packet.data (g x)) :=
  ⟨.rat (Job.normal hj hg 0),.rat (Job.normal hj hg 1),.rat (Job.normal hj hg 2)⟩

theorem unitOK (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    DirOK w (fun x => unitCode (j x).d.packet.data (g x)) :=
  DirOK.scale (Local.root (Job.normSq hj hg)).inv (normalOK hj hg)

theorem axisOK (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    DirOK w (fun x => axisCode (j x).d.packet (f x)) :=
  (unitOK (g:=fun x => (f x).succ) hj (hf.add (Len.const 1))).axis
    (unitOK (g:=fun x => (j x).d.packet.tree.parent (f x)) hj (Job.parent hj hf))

variable {r : X → I → K}

theorem restOK (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    Poly w r (fun x => rest (j x).s (f x)) :=
  Poly.select (Job.bit hj hf) (.fixed 1) (.fixed 0)

theorem backOK (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    Poly w r (fun x => back (j x).s (j x).i (f x)) := by
  have hi : Idx w (fun x => (j x).i) := Job.index hj
  have t := Poly.select (Job.bit hj hi) ((Poly.fixed (f:=r) 1).minus Poly.T) Poly.T
  have u := (Poly.fixed 0).minus (Poly.select (same hf hi) t (restOK hj hf))
  simpa only [decide_eq_true_eq,back,P.z,P.o] using u

theorem gapOK {a : X → Lift} (hj : Fast w (fun x => (j x).word))
    (h : LiftOK w r a) (hg : Idx w g) :
    Aff w r (fun x => gap (j x).d.packet (a x) (g x)) :=
  (Aff.of (h.den.times (.lit (.rat (Job.offset hj hg))))).minus (h.num.dot (normalOK hj hg))

theorem deltaOK {a b : X → Lift} (h : LiftOK w r a) (k : LiftOK w r b) :
    Vec w r (fun x => delta (a x) (b x)) :=
  (h.num.times k.den).minus (k.num.times h.den)

end
end Bloom.Search.RealSpace.Radical.Layer
