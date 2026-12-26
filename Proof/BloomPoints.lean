import BloomSampling

namespace Bloom.Checking.Validation
open Bloom Spatial Search.Binary Search.Binary.Gen Search.Binary.Turn Plan.EmitPlane
open Geometry
open Complexity (pairWords)
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 8000

variable {X Y : Type} {w : X → Word} {v : Y → Word} {n : X → Nat}
  {a : ∀ x, Scheme (n x)}

namespace Table
variable (h : Table w a)
include h

theorem volume : Can w (fun x => ∃ p, ∀ f, 0 < gap (a x) f p) := by
  refine h.somePoint (P:=fun x p => ∀ f, 0 < gap (a x) f p) (fun _ _ _ b => b.volume) ?_
  intro Z u g p k t
  have b := h.pull g k
  refine allFin b.faces ?_
  exact Scalar.zero.lt ((b.liftBy _).valGap (t.lift _) (idx _ _))

theorem facet {f : ∀ x, Fin (n x+1)} (i : Idx w f) :
    Can w (fun x => ∃ p, gap (a x) (f x) p = 0 ∧ ∀ j, j ≠ f x → 0 < gap (a x) j p) := by
  refine h.somePoint (P:=fun x p => gap (a x) (f x) p = 0 ∧ ∀ j, j ≠ f x → 0 < gap (a x) j p)
    (fun _ _ _ b => b.facets _) ?_
  intro Z u g p k t
  have b := h.pull g k
  have l : Idx u (fun z => f (g z)) := i.via g k
  refine ((b.valGap t l).eq Scalar.zero).and (allFin b.faces ?_)
  exact (cfin (idx _ _) (l.lift _)).not.imp
    (Scalar.zero.lt ((b.liftBy _).valGap (t.lift _) (idx _ _)))

theorem facets : Can w (fun x => ∀ f, ∃ p, gap (a x) f p = 0 ∧ ∀ j, j ≠ f → 0 < gap (a x) j p) := by
  refine allFin h.faces ?_
  exact (h.liftBy _).facet (idx _ _)

theorem extremeAt {i : ∀ x, Index (a x)} (l : Idx w i) :
    Can w (fun x => ∀ p, inside (a x) p → keeps (a x) (atV (a x) (i x)) p → atV (a x) (i x) = p) := by
  refine h.allPoints (P:=fun x p => inside (a x) p → keeps (a x) (atV (a x) (i x)) p →
    atV (a x) (i x) = p) (fun _ _ _ b => b.extreme _) ?_
  intro Z u g p k t
  have b := h.pull g k
  have m : Idx u (fun z => i (g z)) := l.via g k
  have r := b.corner m
  exact (b.inPoly t).imp ((b.preserves r t).imp (r.eq t))

theorem extreme : Can w (fun x => ∀ i p, inside (a x) p →
    keeps (a x) (atV (a x) i) p → atV (a x) i = p) := by
  refine allFin h.vertices ?_
  exact (h.liftBy _).extremeAt (idx _ _)

theorem high : Can w (fun x => ∀ p, inside (a x) p → ∀ k, ∃ i,
    keeps (a x) p (atV (a x) i) ∧ coord k p ≤ coord k (atV (a x) i)) := by
  refine h.allPoints (P:=fun x p => inside (a x) p → ∀ k, ∃ i,
    keeps (a x) p (atV (a x) i) ∧ coord k p ≤ coord k (atV (a x) i)) (fun _ _ _ b => b.high) ?_
  intro Z u g p k t
  have b := h.pull g k
  refine (b.inPoly t).imp (Can.forall_fin (f:=fun j z => ∃ i,
    keeps (a (g z)) (p z) (atV (a (g z)) i) ∧
    coord j (p z) ≤ coord j (atV (a (g z)) i)) ?_)
  intro j
  let m := fun z => (a (g z)).vertices.length
  have c := b.liftBy m
  have y := t.lift m
  have r := c.corner (idx u m)
  refine anyFin b.vertices ?_
  exact (c.preserves y r).and ((y.atCoord j).le (r.atCoord j))

theorem low : Can w (fun x => ∀ p, inside (a x) p → ∀ k, ∃ i,
    keeps (a x) p (atV (a x) i) ∧ coord k (atV (a x) i) ≤ coord k p) := by
  refine h.allPoints (P:=fun x p => inside (a x) p → ∀ k, ∃ i,
    keeps (a x) p (atV (a x) i) ∧ coord k (atV (a x) i) ≤ coord k p) (fun _ _ _ b => b.low) ?_
  intro Z u g p k t
  have b := h.pull g k
  refine (b.inPoly t).imp (Can.forall_fin (f:=fun j z => ∃ i,
    keeps (a (g z)) (p z) (atV (a (g z)) i) ∧
    coord j (atV (a (g z)) i) ≤ coord j (p z)) ?_)
  intro j
  let m := fun z => (a (g z)).vertices.length
  have c := b.liftBy m
  have y := t.lift m
  have r := c.corner (idx u m)
  refine anyFin b.vertices ?_
  exact (c.preserves y r).and ((r.atCoord j).le (y.atCoord j))

end Table

end
end Bloom.Checking.Validation
