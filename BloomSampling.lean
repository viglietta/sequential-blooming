import BloomRead
import BloomZone
import SampleCost
import SampleSigns

namespace Bloom.Checking.Validation
open Bloom Spatial Search.Binary Search.Binary.Gen Search.Binary.Turn Plan.EmitPlane
open Geometry
open Complexity (pairWords)
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {X Y : Type} {w : X → Word} {v : Y → Word} {n : X → Nat}
  {a : ∀ x, Scheme (n x)}

open Sampling

namespace Table
variable (h : Table w a)
include h

theorem enumWalls : Enum PlaneQ w (fun x => walls (a x)) := by
  have o : Enum PlaneQ w (fun x => (List.finRange (n x+1)).map (facePlane (a x))) := by
    refine Enum.finRange (hs:=fun x => facePlane (a x)) h.faces ?_ PlaneQ.via
    obtain ⟨⟨u,v,t⟩,k⟩ := (h.liftBy _).plane (idx w (fun x => n x+1))
    exact ⟨u,v,t,Q.sub (Q.const 0) k⟩
  let m := fun x => (a x).vertices.length
  obtain ⟨u,v,t⟩ := (h.liftBy m).vertex (idx w m)
  refine Enum.append o (Enum.append ?_ (Enum.append ?_ ?_))
  · refine Enum.finRange (hs:=fun x => wallX (a x)) h.vertices ?_ PlaneQ.via
    exact ⟨Q.const 1,Q.const 0,Q.const 0,Q.sub (Q.const 0) u⟩
  · refine Enum.finRange (hs:=fun x => wallY (a x)) h.vertices ?_ PlaneQ.via
    exact ⟨Q.const 0,Q.const 1,Q.const 0,Q.sub (Q.const 0) v⟩
  · refine Enum.finRange (hs:=fun x => wallZ (a x)) h.vertices ?_ PlaneQ.via
    exact ⟨Q.const 0,Q.const 0,Q.const 1,Q.sub (Q.const 0) t⟩

theorem somePoint {P : X → V → Prop}
    (stable : ∀ x p q, Zone (a x) p q → (P x p ↔ P x q))
    (test : ∀ {Z : Type} {u : Z → Word} (g : Z → X) (p : Z → V),
      Fast u (fun z => w (g z)) → Vec u p → Can u (fun z => P (g z) (p z))) :
    Can w (fun x => ∃ p, P x p) := by
  have hq := Enum.any (samples_enum h.enumWalls) (fun x q => P x (Sampling.real q))
    (fun g _ t s => test g _ t (Vec.point s))
  refine hq.change ?_
  intro x
  constructor
  · rintro ⟨q,_,u⟩
    exact ⟨_,u⟩
  · rintro ⟨p,u⟩
    obtain ⟨q,m,e⟩ := Sampling.complete (walls (a x)) p
    exact ⟨q,m,(stable x _ p (from_signs e)).mpr u⟩

theorem allPoints {P : X → V → Prop}
    (stable : ∀ x p q, Zone (a x) p q → (P x p ↔ P x q))
    (test : ∀ {Z : Type} {u : Z → Word} (g : Z → X) (p : Z → V),
      Fast u (fun z => w (g z)) → Vec u p → Can u (fun z => P (g z) (p z))) :
    Can w (fun x => ∀ p, P x p) := by
  have c := h.somePoint (P:=fun x p => ¬P x p) (fun x p q b => not_congr (stable x p q b))
    (fun g p t s => (test g p t s).not)
  exact c.not.change fun _ => by simp

end Table

end
end Bloom.Checking.Validation
