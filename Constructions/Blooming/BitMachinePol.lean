import Blooming.BitMachinePiece

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)
open Radical.Uniform (Scalar Dictionary)
variable {A B C X Y : Type} {w : X → Word} {v : Y → Word} {l : X → List ℚ}

abbrev Coef (w : X → Word) (l : X → List ℚ) := Pieces w (fun x => Scalar w x l)

namespace Coef
variable {x y : X → K}
theorem fixed (d : Dictionary w l) (q : ℚ) : Coef w l (fun _ => .rat q) :=
  .leaf (Scalar.fixed q d)
theorem add (a : Coef w l x) (b : Coef w l y) :
    Coef w l (fun t => (x t).add (y t)) := a.pair b K.add (fun _ _ p q => p.add q)
theorem sub (a : Coef w l x) (b : Coef w l y) :
    Coef w l (fun t => (x t).sub (y t)) := a.pair b K.sub (fun _ _ p q => p.sub q)
theorem mul (a : Coef w l x) (b : Coef w l y) :
    Coef w l (fun t => (x t).mul (y t)) := a.pair b K.mul (fun _ _ p q => p.mul q)
theorem inv (a : Coef w l x) :
    Coef w l (fun t => (x t).inv) := a.map K.inv (fun _ p => p.inv)
theorem sign (a : Coef w l x) (s : SignAccess) : Known w (fun t => (x t).sign) := by
  have v (o : Ordering) : Can w (fun t => (x t).sign = o) :=
    a.can (fun _ k => k.sign = o) (fun _ u => s u o)
  refine (Known.branch (v .lt) (Known.const Ordering.lt)
    (Known.branch (v .eq) (Known.const Ordering.eq) (Known.const Ordering.gt))).change ?_
  intro t
  cases (x t).sign <;> rfl
end Coef

structure Tracked (w : X → Word) (l : X → List ℚ) (q : X → Code) : Prop where
  cap : Known w (fun x => (q x).cap)
  coeff : ∀ i, Coef w l (fun x => (q x).get i)

namespace Tracked
variable {p q : X → Code}

theorem use {f : X → A} (h : Known w f) (g : X → A → Code)
    (s : ∀ a, Tracked w l (fun x => g x a)) :
    Tracked w l (fun x => g x (f x)) :=
  ⟨h.use (fun x a => (g x a).cap) (fun a => (s a).cap),
    fun i => h.bind (fun x a => (g x a).get i) (fun a => (s a).coeff i)⟩

theorem sub (a : Tracked w l p) (b : Tracked w l q) :
    Tracked w l (fun x => (p x).sub (q x)) :=
  ⟨a.cap.pair b.cap max,fun i => Coef.sub (a.coeff i) (b.coeff i)⟩

theorem mon {n : X → Nat} {k : X → K} (d : Dictionary w l) (a : Known w n) (b : Coef w l k) :
    Tracked w l (fun x => Code.mon (n x) (k x)) :=
  ⟨a,fun i => Pieces.branch (a.test (· = i)) b (Coef.fixed d 0)⟩

theorem zero (d : Dictionary w l) : Tracked w l (fun _ => Code.zero) := by
  refine ⟨Known.const 0,fun i => ?_⟩
  exact Pieces.branch (Can.const (i = 0)) (Coef.fixed d 0) (Coef.fixed d 0)

theorem neg (d : Dictionary w l) (a : Tracked w l p) :
    Tracked w l (fun x => (p x).neg) := (zero d).sub a

theorem mul (d : Dictionary w l) (a : Tracked w l p) (b : Tracked w l q) :
    Tracked w l (fun x => (p x).mul (q x)) := by
  refine ⟨a.cap.pair b.cap (· + ·),fun i => ?_⟩
  change Coef w l (fun x => Code.sum (fun j => ((p x).get j).mul ((q x).get (i-j))) (i+1))
  generalize i+1 = n
  induction n with
  | zero => exact Coef.fixed d 0
  | succ n ih => exact Coef.add ih (Coef.mul (a.coeff n) (b.coeff (i-n)))

theorem deriv (d : Dictionary w l) (a : Tracked w l p) :
    Tracked w l (fun x => (p x).deriv) :=
  ⟨a.cap.map (· - 1),fun i => Coef.mul (a.coeff (i+1)) (Coef.fixed d (i+1))⟩

theorem index (a : Tracked w l p) (s : SignAccess) : Known w (fun x => (p x).index) := by
  apply Known.map (f:=List.max?)
  refine a.cap.use (fun x n => (List.range (n+1)).filter fun i => !((p x).get i).zero) ?_
  intro n
  generalize List.range (n+1) = iset
  induction iset with
  | nil => exact Known.const []
  | cons i rest ih =>
    simp only [List.filter_cons]
    exact Known.branch (((a.coeff i).sign s).test (fun t => (!(t == Ordering.eq)) = true))
      (ih.map (i::·)) ih

theorem degree (a : Tracked w l p) (s : SignAccess) : Known w (fun x => (p x).degree) :=
  (a.index s).map (·.getD 0)

theorem lead (a : Tracked w l p) (s : SignAccess) : Coef w l (fun x => (p x).lead) :=
  (a.degree s).bind (fun x i => (p x).get i) a.coeff

end Tracked
end Bloom.Search.Binary.Turn
