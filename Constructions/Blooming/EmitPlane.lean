import Blooming.EmitPlanePins

namespace Bloom.Plan.EmitPlane
open Pattern Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord ratWord_represents)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionF.SignedRationalField (ratAdd_polyTime ratSub_polyTime ratMul_polyTime)
open SectionF.SupportingPlaneProgram (Represents)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Target (PointQ)
noncomputable section
variable {X Y : Type} {w : X → Word} {v : Y → Word} {a b : X → ℚ} {n : X → Nat}

variable {r : ∀ x, Planes (n x)} {f g : ∀ x, Face (n x)}
    {t : ∀ x, Triple (n x)} {u z : X → PointQ}

def emitted {m : Nat} (p : Planes m) :=
  Target.code p.raw.packet ((Pattern.vertices m).map p.point)

theorem Source.emit (h : Source w r) : Fast w (fun x => emitted (r x)) := by
  have a := h.size
  have b := a.add (Len.const 16)
  have c : Len w (fun x => ((Pattern.vertices (n x)).map (r x).point).length) :=
    ((a.times 2).add (Len.const 30)).change fun _ => by simp [vertex_count]
  let u (x : X) := n x + 16 + 1
  let j (x : X) := n x + 16
  have faces := (h.via Sigma.fst (outer w u)).read
    (f:=fun x => face x.2) (Named.fin (i:=fun x : Mark u => x.2) (idx w u))
  have front := loop (b.add (Len.const 1)) (faces.1.table.cat faces.2.print)
  have p := h.via Sigma.fst (outer w j)
  have pins := p.pin (i:=fun x => x.2) (idx w j)
  have back := loop b ((number_time (parent_time (i:=fun x : Mark j => x.2) p.size
    (idx w j))).cat pins)
  apply Fast.change (((((number_time b).cat (number_time c)).cat h.vertices).cat front).cat back)
  intro x
  simp only [emitted,Target.code,Raw.packet,Raw.data,vec_eq,Raw.parent_label]
  rfl

theorem uniform : ∃ g : Word → Word, PolyTime g ∧
    ∀ {m : Nat} (p : Planes m), g (tape p) = emitted p := by
  let f (x : Σ m, Planes m) := tape x.2
  obtain ⟨g,t,e⟩ := Source.emit (n:=Sigma.fst) (r:=fun x : Σ m, Planes m => x.2)
    (Fast.self f)
  exact ⟨g,t,fun {_} p => e ⟨_,p⟩⟩

theorem drawing {m : Nat} (p : Planes m) (h : p.Positive) :
    Target.code p.raw.packet h.table.shape.points = emitted p := rfl

theorem integer {m : Nat} (d : IntegerHull.Data m) (h : d.check = true) :
    let p : Planes m :=
      ⟨IntegerHull.normal ∘ d.plane,fun f => (d.plane f).w⟩
    p.Positive ∧ ∀ x ∈ Pattern.vertices m, p.point x = IntegerHull.point (d.vertex x) := by
  intro p
  exact p.necessary (loc:=IntegerHull.point ∘ d.vertex) (d.signs h)

end
end Bloom.Plan.EmitPlane
