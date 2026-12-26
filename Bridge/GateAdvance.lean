import Bridge.GateAdvanceParse

namespace Bridge.GateAdvance
open Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps GateInit

def block : Nat → Word → Word
  | 0, _ => []
  | n+1, z => block n z ++ span z

theorem block_poly (n : Nat) : PolyTime (block n) := by
  induction n with
  | zero => exact const_poly []
  | succ n ih => exact cat_poly ih span_poly

theorem block_size (n : Nat) (z : Word) : (block n z).length = n * (m z + 2) := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block,List.length_append,ih,span_size,Nat.succ_mul]

def go (r : Rule) (z : Word) : Word :=
  Execution.advance r (firstWord z) (secondWord z)

theorem go_pair (r : Rule) (w v : Word) :
    go r (pairWords w v) = Execution.advance r w v := by
  rw [go,firstWord_pair,secondWord_pair]

theorem go_poly (r : Rule) : PolyTime (go r) := by
  have core := parse_poly 10 _ (take_poly secondWord_polyTime (block_poly 10))
    (fun z ys => Controller.encode (nxt r z (decode z ys))) (fun xs => parsed r xs)
  refine polyTime_congr (fun z => ?_) (cat_poly core (drop_poly secondWord_polyTime (block_poly 10)))
  rw [block_size,go,Execution.advance,Controller.step,Controller.rewriteBlock_eq]
  rfl

end Bridge.GateAdvance
