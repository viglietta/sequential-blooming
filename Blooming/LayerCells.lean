import Blooming.LayerForms

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

inductive Slot
  | den | xa | xb | xc | xd | ya | yb | yc | yd | za | zb | zc | zd
  deriving Fintype

def Slot.proj : Slot → Lift → P
  | .den, l => l.den
  | .xa, l => l.num.x.a
  | .xb, l => l.num.x.b
  | .xc, l => l.num.x.c
  | .xd, l => l.num.x.d
  | .ya, l => l.num.y.a
  | .yb, l => l.num.y.b
  | .yc, l => l.num.y.c
  | .yd, l => l.num.y.d
  | .za, l => l.num.z.a
  | .zb, l => l.num.z.b
  | .zc, l => l.num.z.c
  | .zd, l => l.num.z.d

abbrev Reg := Slot × Fin 17
def cells (a : Lift) (i : Reg) := (i.1.proj a).code.get i.2.val

set_option maxHeartbeats 800000 in
theorem access {a : X → Lift} {f : X → I → K} :
    LiftOK w f a ↔ ∀ i, Read w f (fun x => cells (a x) i) := by
  constructor
  · intro h
    rintro ⟨i,j⟩
    cases i
    · exact h.den j.val (by omega)
    · exact h.num.x.a₁ j.val (by omega)
    · exact h.num.x.a₂ j.val (by omega)
    · exact h.num.x.a₃ j.val (by omega)
    · exact h.num.x.a₄ j.val (by omega)
    · exact h.num.y.a₁ j.val (by omega)
    · exact h.num.y.a₂ j.val (by omega)
    · exact h.num.y.a₃ j.val (by omega)
    · exact h.num.y.a₄ j.val (by omega)
    · exact h.num.z.a₁ j.val (by omega)
    · exact h.num.z.a₂ j.val (by omega)
    · exact h.num.z.a₃ j.val (by omega)
    · exact h.num.z.a₄ j.val (by omega)
  intro h
  exact ⟨fun j e => h ⟨.den,⟨j,by omega⟩⟩,
    ⟨⟨fun j e => h ⟨.xa,⟨j,by omega⟩⟩,
    fun j e => h ⟨.xb,⟨j,by omega⟩⟩,
    fun j e => h ⟨.xc,⟨j,by omega⟩⟩,
    fun j e => h ⟨.xd,⟨j,by omega⟩⟩⟩,
    ⟨fun j e => h ⟨.ya,⟨j,by omega⟩⟩,
    fun j e => h ⟨.yb,⟨j,by omega⟩⟩,
    fun j e => h ⟨.yc,⟨j,by omega⟩⟩,
    fun j e => h ⟨.yd,⟨j,by omega⟩⟩⟩,
    ⟨fun j e => h ⟨.za,⟨j,by omega⟩⟩,
    fun j e => h ⟨.zb,⟨j,by omega⟩⟩,
    fun j e => h ⟨.zc,⟨j,by omega⟩⟩,
    fun j e => h ⟨.zd,⟨j,by omega⟩⟩⟩⟩⟩

theorem reg_lift (a : X → Lift) :
    LiftOK w (fun x => cells (a x)) a := access.mpr (fun i => Read.slot i)

theorem LiftOK.via {a : X → Lift} (h : LiftOK w blank a) (j : Y → X)
    (q : Fast v (fun y => w (j y))) : LiftOK v blank (fun y => a (j y)) := by
  apply access.mpr
  exact fun i => Read.localK ((finish (access.mp h i)).via j q)

theorem chain (a : X → Nat → Lift) {n : X → Nat} (h : Len w n)
    (base : LiftOK w blank (fun x => a x 0))
    (step : LiftOK (more w n) (fun y => cells (a y.1 y.2.val)) (fun y => a y.1 (y.2.val+1))) :
    LiftOK w blank (fun x => a x (n x)) := by
  apply access.mpr
  intro i
  apply Read.localK
  exact iterate (fun x k => cells (a x k)) h
    (fun j => finish (access.mp base j)) (access.mp step) i

end
end Bloom.Search.RealSpace.Radical.Layer
