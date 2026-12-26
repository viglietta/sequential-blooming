import Blooming.LayerPoly

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

structure Aff (w : X → Word) (f : X → I → K) (a : X → Form) : Prop where
  a₁ : Poly w f (fun x => (a x).a)
  a₂ : Poly w f (fun x => (a x).b)
  a₃ : Poly w f (fun x => (a x).c)
  a₄ : Poly w f (fun x => (a x).d)

structure Vec (w : X → Word) (f : X → I → K) (a : X → Forms) : Prop where
  x : Aff w f (fun y => (a y).x)
  y : Aff w f (fun y => (a y).y)
  z : Aff w f (fun y => (a y).z)

structure DirOK (w : X → Word) (d : X → Dir) : Prop where
  x : Local w (fun a => (d a).x)
  y : Local w (fun a => (d a).y)
  z : Local w (fun a => (d a).z)

structure LiftOK (w : X → Word) (f : X → I → K) (a : X → Lift) : Prop where
  den : Poly w f (fun x => (a x).den)
  num : Vec w f (fun x => (a x).num)

variable {f : X → I → K} {a b : X → Form} {u t : X → Forms} {d e : X → Dir}
    {p : X → P} {l : X → Lift}

theorem Aff.of (h : Poly w f p) : Aff w f (fun x => Form.of (p x)) :=
  ⟨.fixed 0,.fixed 0,.fixed 0,h⟩
theorem Aff.plus (h : Aff w f a) (k : Aff w f b) : Aff w f (fun x => (a x).add (b x)) :=
  ⟨h.a₁.plus k.a₁,h.a₂.plus k.a₂,h.a₃.plus k.a₃,h.a₄.plus k.a₄⟩
theorem Aff.minus (h : Aff w f a) (k : Aff w f b) : Aff w f (fun x => (a x).sub (b x)) :=
  ⟨h.a₁.minus k.a₁,h.a₂.minus k.a₂,h.a₃.minus k.a₃,h.a₄.minus k.a₄⟩
theorem Aff.times (h : Aff w f a) (k : Poly w f p) : Aff w f (fun x => (a x).mul (p x)) :=
  ⟨k.times h.a₁,k.times h.a₂,k.times h.a₃,k.times h.a₄⟩
theorem Aff.drop (h : Aff w f a) : Aff w f (fun x => (a x).drop) :=
  ⟨h.a₂,h.a₃,.fixed 0,h.a₄⟩

theorem Vec.of (h : DirOK w d) : Vec w f (fun x => Forms.of (d x)) :=
  ⟨.of (.lit h.x),.of (.lit h.y),.of (.lit h.z)⟩
theorem Vec.plus (h : Vec w f u) (k : Vec w f t) : Vec w f (fun x => (u x).add (t x)) :=
  ⟨h.x.plus k.x,h.y.plus k.y,h.z.plus k.z⟩
theorem Vec.minus (h : Vec w f u) (k : Vec w f t) : Vec w f (fun x => (u x).sub (t x)) :=
  ⟨h.x.minus k.x,h.y.minus k.y,h.z.minus k.z⟩
theorem Vec.times (h : Vec w f u) (k : Poly w f p) : Vec w f (fun x => (u x).mul (p x)) :=
  ⟨h.x.times k,h.y.times k,h.z.times k⟩
theorem Vec.dot (h : Vec w f u) (k : DirOK w d) : Aff w f (fun x => (u x).inner (d x)) :=
  ((h.x.times (.lit k.x)).plus (h.y.times (.lit k.y))).plus (h.z.times (.lit k.z))
theorem Vec.cross (h : Vec w f u) (k : DirOK w d) : Vec w f (fun x => (u x).wedge (d x)) :=
  ⟨(h.z.times (.lit k.y)).minus (h.y.times (.lit k.z)),
    (h.x.times (.lit k.z)).minus (h.z.times (.lit k.x)),
    (h.y.times (.lit k.x)).minus (h.x.times (.lit k.y))⟩

theorem DirOK.dot (h : DirOK w d) (k : DirOK w e) :
    Local w (fun x => (d x).inner (e x)) :=
  ((h.x.mul k.x).add (h.y.mul k.y)).add (h.z.mul k.z)

theorem DirOK.scale {a : X → K} (h : Local w a) (k : DirOK w d) :
    DirOK w (fun x => Dir.scale (a x) (d x)) :=
  ⟨h.mul k.x,h.mul k.y,h.mul k.z⟩

theorem DirOK.axis (h : DirOK w d) (k : DirOK w e) :
    DirOK w (fun x => (d x).axis (e x)) :=
  scale ((Local.rat (q:=fun _ => 1) (Fast.const _)).add (h.dot k)).inv
    ⟨(h.y.mul k.z).sub (h.z.mul k.y),(h.z.mul k.x).sub (h.x.mul k.z),
      (h.x.mul k.y).sub (h.y.mul k.x)⟩

theorem LiftOK.start : LiftOK w f (fun _ => Lift.start) :=
  ⟨.fixed 1,⟨⟨.fixed 1,.fixed 0,.fixed 0,.fixed 0⟩,⟨.fixed 0,.fixed 1,.fixed 0,.fixed 0⟩,
    ⟨.fixed 0,.fixed 0,.fixed 1,.fixed 0⟩⟩⟩

theorem LiftOK.move (h : LiftOK w f l) (a : DirOK w d) (b : DirOK w e) (q : Poly w f p) :
    LiftOK w f (fun x => (l x).move (d x) (e x) (p x)) := by
  have r := (h.num.minus ((Vec.of a).times h.den)).cross b
  have m := (Poly.fixed 1).plus ((q.times q).times (Poly.lit (b.dot b)))
  exact ⟨m.times h.den,((h.num.times m).plus (r.times ((Poly.fixed 2).times q))).plus
    ((r.cross b).times ((Poly.fixed 2).times (q.times q)))⟩

end
end Bloom.Search.RealSpace.Radical.Layer
