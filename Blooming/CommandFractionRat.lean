import Blooming.CommandFractionRatStep

namespace Bloom.Plan.EmitPlane
open Search.Binary.Gen
open Complexity ConvexUnfolding Bridge GateInit
open SectionE.RegisteredPairMaps SectionF.RegisteredListFold
open SectionI.Reg (ratWord ratWord_represents mapWith mapWith_spec mapWith_polyTime)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionF.SignedRationalField
open SectionF.SupportingPlaneProgram (Represents represents_zero)
open SectionE.SignedRationalNormalization (encode)
noncomputable section
namespace RationalSum

def zero : Word := encode false [] [true]
def total (v : Word) := normW
  (foldWord step (pairWords zero (mapWith id (pairWords v v))))

theorem total_time : PolyTime total :=
  normW_polyTime.comp ((foldWord_polyTime step fast 4 0 width).comp (pair_poly
    (const_poly zero) ((mapWith_polyTime id polyTime_id).comp (pair_poly polyTime_id polyTime_id))))

theorem sum (l : List ℚ) (ctx : Word) {x : Word} {u : ℚ} (p : Represents x u)
    (bound : (digits x).length + (encodeList (l.map ratWord)).length ≤ ctx.length + 1) :
    Represents (((l.map ratWord).map (pairWords ctx)).foldl
      (fun a d => step (pairWords a d)) x) (u+l.sum) := by
  induction l generalizing x u with
  | nil => simpa using p
  | cons a l ih =>
    simp only [List.map_cons,encodeList,SectionF.RegisteredListFold.pairWords_length] at bound
    have v := add p (ratWord_represents a) ctx (by omega)
    simp only [List.map_cons,List.foldl_cons,List.sum_cons,←add_assoc]
    exact ih v.1 (by have := v.2;omega)

theorem total_eq (l : List ℚ) : total (encodeList (l.map ratWord)) = ratWord l.sum := by
  rw [total,mapWith_spec,foldWord_spec]
  apply normW_ratWord
  have h := sum l (encodeList (l.map ratWord)) represents_zero
    (by rw [show (digits (encode false [] [true])).length = 1 by rfl];omega)
  rw [zero_add] at h
  exact h

end RationalSum

theorem sum_rat {X : Type} {w : X → Word} {n : X → Nat} {a : ∀ x, Fin (n x) → ℚ}
    (h : Len w n) (k : Q (more w n) (fun t => a t.1 t.2)) :
    Q w (fun x => ((List.finRange (n x)).map (a x)).sum) := by
  apply Fast.change ((Compact.Emit.run h k).call RationalSum.total_time)
  intro x
  simpa only [List.map_map,Function.comp_def] using
    RationalSum.total_eq ((List.finRange (n x)).map (a x))

end
end Bloom.Plan.EmitPlane
