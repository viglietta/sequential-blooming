import BloomPoints
import BloomValid

namespace Bloom.Checking
open Spatial Search.Binary Search.Binary.Gen Search.Binary.Turn Plan.EmitPlane
open Geometry Validation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {X : Type} {w : X → Word} {n : X → Nat} {a : ∀ x, Scheme (n x)}

namespace Validation.Table
variable (h : Table w a)
include h

theorem contained : Can w (fun x => ∀ j, inside (a x) (atV (a x) j)) := by
  refine allFin h.vertices ?_
  exact (h.liftBy _).inPoly ((h.liftBy _).corner (idx _ _))

theorem joint {i : ∀ x, Fin (n x)} (k : Idx w i) :
    Can w (fun x => inside (a x) (toV ((a x).pin (i x))) ∧
      gap (a x) (i x).succ (toV ((a x).pin (i x))) = 0 ∧
      gap (a x) ((a x).packet.tree.parent (i x)) (toV ((a x).pin (i x))) = 0 ∧
      ∃ j : Index (a x), atV (a x) j ≠ toV ((a x).pin (i x)) ∧
        shared (a x) (i x).succ ((a x).packet.tree.parent (i x)) j) := by
  have t : Vec w (fun x => toV ((a x).pin (i x))) := Vec.point (h.pin k)
  have u : Idx w (fun x => (i x).succ) := Len.add k (Len.const 1)
  have v := h.parent k
  refine (h.inPoly t).and (((h.valGap t u).eq Scalar.zero).and
    (((h.valGap t v).eq Scalar.zero).and (anyFin h.vertices ?_)))
  let m := fun x => (a x).vertices.length
  have b := h.liftBy m
  have r := b.corner (idx w m)
  exact (r.eq (t.lift m)).not.and (((b.valGap r (u.lift m)).eq Scalar.zero).and
    ((b.valGap r (v.lift m)).eq Scalar.zero))

theorem check : Can w (fun x => Valid (a x)) := by
  have jt := allFin (p:=fun x i => inside (a x) (toV ((a x).pin i)) ∧
    gap (a x) i.succ (toV ((a x).pin i)) = 0 ∧
    gap (a x) ((a x).packet.tree.parent i) (toV ((a x).pin i)) = 0 ∧
    ∃ j : Index (a x), atV (a x) j ≠ toV ((a x).pin i) ∧
      shared (a x) i.succ ((a x).packet.tree.parent i) j)
    h.hinges ((h.liftBy _).joint (idx _ _))
  refine (h.volume.and (h.facets.and (h.contained.and (h.extreme.and
    (h.high.and (h.low.and jt)))))).change ?_
  intro x
  constructor
  · rintro ⟨b,c,d,e,f,g,j⟩
    exact ⟨b,c,d,e,f,g,j⟩
  · intro b
    exact ⟨b.volume,b.facets,b.contained,b.extreme,b.high,b.low,b.hinges⟩

end Validation.Table

theorem admissible (p : ∀ x, Search.Packet (n x)) (vs : X → List Target.PointQ)
    (h : Fast w (fun x => Target.code (p x) (vs x))) :
    Can w (fun x => Admissible (p x) (vs x)) :=
  (Validation.Table.check (a:=fun x => ⟨p x,vs x⟩) h).change (fun _ => valid_iff _)

private theorem integral {q : X → ℚ} (h : Q w q) : Can w (fun x => (q x).den = 1) := by
  have z : Fast w (fun x => Target.natural (q x).den) := by
    apply h.print.tail.numTail.change
    intro x
    simp [Target.scalar,number_read]
  refine (Can.bit (z.eq (Fast.const (Target.natural 1)))).change ?_
  intro x
  simp only [decide_eq_true_eq]
  have read (k : Nat) : (number (Target.natural k)).1 = k := by
    have e := number_read k []
    simp only [List.append_nil] at e
    rw [e]
  exact ⟨fun e => by rw [← read (q x).den,e,read],congrArg Target.natural⟩

theorem integer_vertices (p : ∀ x, Search.Packet (n x)) (vs : X → List Target.PointQ)
    (h : Fast w (fun x => Target.code (p x) (vs x))) :
    Can w (fun x => ∀ q ∈ vs x, q.1.den = 1 ∧ q.2.1.den = 1 ∧ q.2.2.den = 1) := by
  have t : Table w (fun x => (⟨p x,vs x⟩ : Scheme (n x))) := h
  let m := fun x => (vs x).length
  let ok := fun q : Target.PointQ => q.1.den = 1 ∧ q.2.1.den = 1 ∧ q.2.2.den = 1
  have r := (t.liftBy m).vertex (idx w m)
  refine (allFin (p:=fun x i => ok ((vs x).get i)) t.vertices
    ((integral r.1).and ((integral r.2.1).and (integral r.2.2)))).change ?_
  intro x
  constructor
  · intro b q e
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp e
    exact b i
  exact fun b i => b _ (List.get_mem (vs x) i)

end
end Bloom.Checking
