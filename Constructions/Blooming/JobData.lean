import Blooming.JobDataBase
import Blooming.CompactPrint

namespace Bloom.Search.Binary.Turn.Job
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → Job}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

open SectionI.Reg (ratWord_represents)
open SectionI.Reg4 (normW_polyTime normW_ratWord)
open SectionF.SignedRationalField (ratAdd_polyTime ratMul_polyTime)
open SectionF.SupportingPlaneProgram (Represents)

private theorem scalarWord {v : X → Word} (h : Fast w v) :
    Fast w (fun x => ratWord (Binary.scalar (v x)).1) := by
  have d := h.tail.numTail.numBits
  have r := h.sign.pair (h.tail.numBits.pair d)
  apply Fast.change (d.emptyValue.branch (Fast.const (ratWord 0)) (r.call normW_polyTime))
  intro x
  simp only [decide_eq_true_eq]
  exact norm_ok _

private theorem tripleWord {v : X → Word} (h : Fast w v) (k : Fin 3) :
    Fast w (fun x => ratWord ((readMany scalar 3 (v x)).1 k)) := by
  have a : Shrink (fun v => (scalar v).2) := ⟨(Fast.self id).after.done,after_small⟩
  apply Fast.change (scalarWord (h.iter a (Len.const k.val)))
  intro x
  simp only [fetch]

private theorem normalWord (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) (k : Fin 3) :
    Fast w (fun x => ratWord ((j x).d.packet.data (.inl (g x,k)))) := by
  apply Fast.change (tripleWord ((raw hj).iter face_shrink hg) k)
  intro x
  change _ = ratWord (((extract (j x).d.packet).planes (g x)).1 k)
  rw [← parseTail_ok,plane]
  rfl

theorem normal (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) (k : Fin 3) :
    Fast w (fun x => Binary.rational ((j x).d.packet.data (.inl (g x,k)))) :=
  (normalWord hj hg k).rational

theorem offset (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Fast w (fun x => Binary.rational ((j x).d.packet.data (.inr (.inl (g x))))) := by
  apply Fast.change ((raw hj).iter face_shrink hg).after.after.after.scalar
  intro x
  change _ = Binary.rational (((extract (j x).d.packet).planes (g x)).2)
  rw [← parseTail_ok,plane]
  simp only [readFace,remaining]
  rfl

theorem pin (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) (k : Fin 3) :
    Fast w (fun x => Binary.rational ((j x).d.packet.data (.inr (.inr (f x,k))))) := by
  have start := (raw hj).iter face_shrink ((size hj).add (Len.const 1))
  apply Fast.change (tripleWord (start.iter hinge_shrink hf).numTail k).rational
  intro x
  change _ = Binary.rational (((extract (j x).d.packet).joints (f x)).2 k)
  rw [← parseTail_ok,hinge]
  rfl

private theorem square {a : X → ℚ} (h : Fast w (fun x => ratWord (a x))) :
    Fast w (fun x => ratWord (a x * a x)) :=
  (((h.pair h).call ratMul_polyTime).call normW_polyTime).change fun x =>
    normW_ratWord (Represents.mul (ratWord_represents (a x)) (ratWord_represents (a x)))

private theorem plus {a b : X → ℚ} (h : Fast w (fun x => ratWord (a x)))
    (k : Fast w (fun x => ratWord (b x))) : Fast w (fun x => ratWord (a x + b x)) :=
  (((h.pair k).call ratAdd_polyTime).call normW_polyTime).change fun x =>
    normW_ratWord (Represents.add (ratWord_represents (a x)) (ratWord_represents (b x)))

theorem normSq (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Fast w (fun x => Binary.rational (RealSpace.Budget.normSq (j x).d.packet.data (g x))) :=
  (plus (plus (square (normalWord hj hg 0)) (square (normalWord hj hg 1)))
    (square (normalWord hj hg 2))).rational

theorem dictionary (hj : Fast w (fun x => (j x).word)) :
    Dictionary w (fun x => RealSpace.Budget.roots (j x).d.packet) := by
  let n x := (j x).n+1
  have h := normSq (j:=fun p : Mark n => j p.1) (g:=fun p => p.2) (hj.lift n) (idx w n)
  apply Fast.change (Compact.Emit.run ((size hj).add (Len.const 1)) h)
  intro x
  simp only [RealSpace.Budget.roots,List.map_map]
  rfl

end Bloom.Search.Binary.Turn.Job
