import Blooming.EmitPlaneField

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

def digits (x : Word) := secondWord (secondWord x)
def step (p : Word) :=
  let x := firstWord p
  let y := secondWord p
  (ratAdd (pairWords x (secondWord y))).take (x ++ y ++ y ++ y ++ y).length

theorem fast : PolyTime step :=
  take_poly (ratAdd_polyTime.comp (pair_poly firstWord_polyTime
    (secondWord_polyTime.comp secondWord_polyTime)))
    (cat_poly (cat_poly (cat_poly (cat_poly firstWord_polyTime secondWord_polyTime)
      secondWord_polyTime) secondWord_polyTime) secondWord_polyTime)

theorem width (a d : Word) :
    (step (pairWords a d)).length ≤ a.length + 4*d.length + 0 := by
  simp only [step,firstWord_pair,secondWord_pair,List.length_append,List.length_take]
  omega

theorem add {x y : Word} {u v : ℚ} (p : Represents x u) (q : Represents y v)
    (ctx : Word) (bound : (digits x).length ≤ ctx.length + 1) :
    let z := step (pairWords x (pairWords ctx y))
    Represents z (u+v) ∧ (digits z).length ≤ (digits x).length + y.length := by
  have h := p.add q
  obtain ⟨s,n,d,rfl,_,_⟩ := p
  obtain ⟨t,m,e,rfl,_,_⟩ := q
  have w := ratAdd_field_lengths s t n d m e
  simp only [digits,encode,secondWord_pair] at bound
  simp only [step,firstWord_pair,secondWord_pair,ratAdd_encode] at h ⊢
  rw [List.take_of_length_le]
  · refine ⟨h,?_⟩
    simp only [digits,encode,secondWord_pair,
      SectionF.RegisteredListFold.pairWords_length,List.length_cons,List.length_nil]
    omega
  · simp only [encode,SectionF.RegisteredListFold.pairWords_length,
      List.length_append,List.length_cons,List.length_nil]
    omega

end RationalSum
end
end Bloom.Plan.EmitPlane
