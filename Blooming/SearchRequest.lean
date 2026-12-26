import Blooming.SearchChoose

namespace Bloom.Search.Binary.Local
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps GateInit
open Gen

def data (z : Word) : Raw (m z) := (parse (firstWord z)).2

def ask (mode : Mode) (z : Word) (ys : List Nat) : Word :=
  match (decode z ys).1 with
  | .run 0 a b => prepared mode (firstWord z).length (data z) a b
  | _ => []

theorem ask_time (h : Source (fun z => z) data) (mode : Mode) (xs : List Scalar) :
    PolyTime (fun z => ask mode z (eval xs z)) := by
  match xs with
  | p :: d :: i :: a :: b :: tail =>
    have v := h.choose (s:=fun z => Masks.decode (m z) (a.val z))
      (z:=fun z => Masks.decode (m z) (b.val z))
      ⟨_,a.property.mask,fun _ => rfl⟩ ⟨_,b.property.mask,fun _ => rfl⟩
      ⟨_,one_time a.property.mask b.property.mask,fun _ => rfl⟩
      (((Fast.self (fun z => z)).call firstWord_polyTime).len) mode
    refine polyTime_congr (fun z => ?_) (cond_poly (p.property.eq (Num.fixed 0))
      (cond_poly (d.property.eq (Num.fixed 0)) v.done (const_poly [])) (const_poly []))
    simp only [eval,List.map_cons,List.headD_cons,ask,decode,decide_eq_true_eq]
    generalize p.val z = q
    generalize d.val z = e
    match q with
    | 0 => cases e <;> rfl
    | 1 | 2 | _+3 => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] =>
    refine polyTime_congr (fun z => ?_) (const_poly [])
    rw [ask,decode_short _ _ (by simp [eval])]

theorem prompt_from_source (h : Source (fun z => z) data) (mode : Mode) :
    PolyTime (fun p => prompt mode (firstWord p) (secondWord p)) := by
  have core := parse_poly 10 _ (take_poly secondWord_polyTime (block_poly 10))
    (ask mode) (ask_time h mode)
  refine polyTime_congr (fun z => ?_) core
  rw [block_size]
  unfold prompt job ticket Controller.request ask
  change (match (Controller.front (m z) ((secondWord z).take (10*(m z+2)))).1 with
    | .run 0 a b => prepared mode (firstWord z).length (data z) a b
    | _ => []) = _
  generalize Controller.front (m z) _ = s
  rcases s with ⟨t,k⟩
  cases t with
  | run d a b => cases d with
    | zero => simp only [prepared,data,m]; cases candidate a b <;> rfl
    | succ d => rfl
  | _ => rfl

end Bloom.Search.Binary.Local
