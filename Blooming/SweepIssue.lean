import Blooming.SweepSearch
import Blooming.SearchNext

namespace Bloom.Search.Binary.Turn
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps
open GateInit Local

def code {n : Nat} (w : Word) (s t : Pose n) :=
  pairWords w (pairWords (Bridge.hinges s) (Bridge.hinges t))

def issue (w z : Word) :=
  let n := (parse w).1
  match Controller.request n (z.take (10*(n+2))) with
  | none => []
  | some (s,t) => code w s t

theorem size (w z : Word) : (issue w z).length ≤ 5*w.length+2 := by
  have h : (parse w).1 ≤ w.length := Nat.min_le_right _ _
  unfold issue
  dsimp only
  split
  · exact Nat.zero_le _
  · simp only [code,pairWords_length,Bridge.hinges,List.length_ofFn]
    omega

def tests (replyBit : Word → Bool) : EdgeTest := fun w s t =>
  Local.answer (replyBit (code w s t)) s t

theorem change (f : Word → Bool) (mode : Mode) (w z : Word) :
    Controller.step (tests f w) z = next mode w z (f (issue w z)) := by
  rw [reply]
  simp only [Controller.step,Controller.rewriteBlock]
  congr 2
  unfold issue
  dsimp only
  generalize Controller.request _ _ = p
  rcases p with _|⟨s,t⟩ <;> rfl

def ask (z : Word) (ys : List Nat) : Word :=
  match (Local.decode z ys).1 with
  | .run 0 a b => code (firstWord z) a b
  | _ => []

theorem ask_time (xs : List Scalar) :
    PolyTime (fun z => ask z (Local.eval xs z)) := by
  match xs with
  | p :: d :: i :: a :: b :: tail =>
    have v := pair_poly firstWord_polyTime (pair_poly a.property.mask b.property.mask)
    refine polyTime_congr (fun z => ?_) (cond_poly (p.property.eq (Num.fixed 0))
      (cond_poly (d.property.eq (Num.fixed 0)) v (const_poly [])) (const_poly []))
    simp only [Local.eval,List.map_cons,List.headD_cons,ask,Local.decode,decide_eq_true_eq]
    generalize p.val z = q
    generalize d.val z = e
    match q with
    | 0 => cases e <;> rfl
    | 1 | 2 | _+3 => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] =>
    refine polyTime_congr (fun z => ?_) (const_poly [])
    rw [ask,decode_short _ _ (by simp [Local.eval])]

theorem issue_time :
    PolyTime (fun p => issue (firstWord p) (secondWord p)) := by
  have core := parse_poly 10 _ (take_poly secondWord_polyTime (block_poly 10))
    ask ask_time
  refine polyTime_congr (fun z => ?_) core
  rw [block_size]
  unfold issue Controller.request ask
  dsimp only
  change (match (Controller.front (m z) ((secondWord z).take (10*(m z+2)))).1 with
    | .run 0 a b => code (firstWord z) a b
    | _ => []) = _
  generalize Controller.front (m z) _ = s
  rcases s with ⟨t,k⟩
  cases t with
  | run d a b => cases d with
    | zero => rfl
    | succ d => rfl
  | _ => rfl

end Bloom.Search.Binary.Turn
