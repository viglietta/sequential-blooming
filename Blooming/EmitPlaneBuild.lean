import Blooming.EmitPlaneRidges
import Blooming.EmitPlaneReduction

namespace Bloom.Plan.EmitPlane
open Pattern Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList)
open Target (PointQ)
noncomputable section

variable {X Y : Type} {w : X → Word} {v : Y → Word} {a : X → ℚ}
    {n k : X → Nat} {b : ∀ x, Seed (n x)} {p q r : X → Support}
    {u z : X → PointQ}

private theorem fields {n : Nat} (b : Seed n) :
    (List.finRange (n+17)).map (fun i => plane b.planes (face i)) =
    [Support.base.pack] ++ ((List.finRange n).map fun i => (b.strip (i.val+1)).pack) ++
    (List.finRange 16).map fun i => (b.row (named i)).pack := by
  rw [List.finRange_succ,List.map_cons,List.map_map,← List.ofFn_eq_map,
    List.ofFn_add,List.ofFn_eq_map,List.ofFn_eq_map]
  have p (i : Fin n) :
      plane b.planes (face (Fin.succ (i.castLE (Nat.le_add_right n 16)))) =
        (b.strip (i.val+1)).pack := by
    have h : Fin.castLE (Nat.le_add_right n 16) i = Pattern.idx (.inr i) := rfl
    rw [h,face,Fin.cases_succ,read_idx]
    rfl
  have q (i : Fin 16) :
      plane b.planes (face (Fin.succ (Fin.natAdd n i))) = (b.row (named i)).pack := by
    have h : Fin.natAdd n i = Pattern.idx (n:=n) (.inl (named i)) := by
      apply Fin.ext
      simp [Pattern.idx]
    rw [h,face,Fin.cases_succ,read_idx]
    rfl
  simp only [Function.comp_def,p,q]
  rfl

theorem SeedFast.emit (s : SeedFast w b) : Source w (fun x => (b x).planes) := by
  have h (l : List (Fin 16)) :
      Fast w (fun x => encodeList (l.map fun i => ((b x).row (named i)).pack)) := by
    induction l with
    | nil => exact Fast.const []
    | cons i _ ih =>
      apply Fast.change ((Compact.Emit.frame (s.row (named i)).pack).cat ih)
      intro x
      simp [Compact.Emit.quote,encodeList,pairWords,List.append_assoc]
  have a := s.via Sigma.fst (outer w n)
  have d := a.strip ((Search.Binary.Gen.idx w n).add (Len.const 1)) (fun x => x.2.isLt)
  have r := Compact.Emit.run s.size d.pack
  apply Fast.change (s.size.pair
    (((Fast.const (encodeList [Support.base.pack])).cat r).cat (h (List.finRange 16))))
  intro x
  simp only [tape,rows,fields,Compact.Emit.app]

open Compact Compact.Emit

def RationalBuild :=
  ∃ b : ∀ i : NCLWord.Input, Seed (Logic.N (register (fixed i))),
    SeedFast original b ∧ ∀ i, Nonempty (Physical (fixed i) (b i).planes)

theorem RationalBuild.marked : RationalBuild → MarkedPlanes := by
  rintro ⟨b,g,h⟩
  exact ⟨fun i => (b i).planes,g.emit,h⟩

theorem RationalBuild.complete (h : RationalBuild) : Angular.Goal ∧ Target.Goal :=
  EmitPlane.complete h.marked

end
end Bloom.Plan.EmitPlane
