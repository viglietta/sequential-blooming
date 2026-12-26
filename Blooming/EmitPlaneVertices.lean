import Blooming.EmitPlaneLabels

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

variable {bdy : ∀ x, Triple (n x) → Word}

def Local (w : X → Word) (bdy : ∀ x, Triple (n x) → Word) :=
  ∀ {Y : Type} {v : Y → Word} (e : Y → X), Fast v (fun y => w (e y)) →
    ∀ t : ∀ y, Triple (n (e y)), Cursor v t → Fast v (fun y => bdy (e y) (t y))

set_option maxHeartbeats 1000000 in
theorem fixed_time (d : Len w n) (h : Local w bdy) :
    Fast w (fun x => (Pattern.fixed (n x)).flatMap (bdy x)) := by
  have a := h id (Fast.self w)
  simp only [Pattern.fixed,List.flatMap_cons,List.flatMap_nil]
  repeat' first | apply Fast.cat | exact Fast.const [] | apply a
  all_goals constructor
  all_goals first | exact Named.base n | exact Named.const d _ |
    exact Named.link d d (fun _ => Nat.le_refl _)

theorem sweep_time (d : Len w n) (h : Local w bdy) :
    Fast w (fun x => (vertices (n x)).flatMap (bdy x)) := by
  have a := h Sigma.fst (outer w n)
  have c := Named.const (d.lift n) .C
  have k := Named.const (d.lift n) .guard
  have s := Named.link (idx w n) (d.lift n) (fun y => y.2.isLt.le)
  have z := Named.strip (i:=fun y : Mark n => y.2) (idx w n)
  have p := loop d (a (fun y => rowC y.2) ⟨c,s,z⟩)
  have q := loop d (a (fun y => rowW y.2) ⟨k,s,z⟩)
  apply Fast.change (((fixed_time d h).cat p).cat q)
  intro x
  rw [vertices,List.flatMap_append,List.flatMap_append,List.flatMap_map,List.flatMap_map]

theorem Source.via (s : Source w r) (e : Y → X) (h : Fast v (fun y => w (e y))) :
    Source v (fun y => r (e y)) := Fast.via s e h

theorem Source.vertices (s : Source w r) :
    Fast w (fun x => ((Pattern.vertices (n x)).map (r x).point).flatMap Target.point) := by
  have e : Local w (fun x t => Target.point ((r x).point t)) :=
    fun e h _ p => ((s.via e h).meet p).print
  exact (sweep_time s.size e).change fun _ => by rw [List.flatMap_map]

end
end Bloom.Plan.EmitPlane
