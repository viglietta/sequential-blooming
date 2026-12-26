import Blooming.SearchFields

namespace Bloom.Search.Binary.Local
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps GateInit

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

theorem reply (mode : Mode) (w z : Word) (r : Bool) :
    next mode w z r = Controller.step (answer (n:=(parse w).1) r) z := by
  simp only [next,Controller.step,Controller.rewriteBlock]
  congr 2
  unfold job ticket
  generalize Controller.request _ _ = p
  rcases p with _|⟨s,t⟩
  · rfl
  · simp only [Controller.answer,answer]
    cases candidate s t <;> rfl

theorem next_time (mode : Mode) (r : Bool) :
    PolyTime (fun p => next mode (firstWord p) (secondWord p) r) := by
  have core := parse_poly 10 _ (take_poly secondWord_polyTime (block_poly 10))
    (fun z ys => Controller.encode (nxt r z (decode z ys))) (fun xs => parsed r xs)
  refine polyTime_congr (fun z => ?_) (cat_poly core (drop_poly secondWord_polyTime (block_poly 10)))
  rw [block_size,reply,Controller.step,Controller.rewriteBlock_eq]
  rfl

theorem upper (P : RealProcedure) (mode : Mode)
    (issue : PolyTime (fun p => prompt mode (firstWord p) (secondWord p))) :
    Target.Member mode :=
  Driver.upper P mode issue (next_time mode)

end Bloom.Search.Binary.Local
