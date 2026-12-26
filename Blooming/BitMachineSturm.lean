import Blooming.BitMachinePol

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)
open Radical.Uniform (Scalar Dictionary)
variable {A B C X Y : Type} {w : X → Word} {v : Y → Word} {l : X → List ℚ}
namespace Tracked

variable {p q : X → Code}

theorem branch {c : X → Prop} [DecidablePred c] (e : Can w c) (a : Tracked w l p)
    (b : Tracked w l q) : Tracked w l (fun x => if c x then p x else q x) := by
  constructor
  · apply (Known.branch e a.cap b.cap).change
    intro x
    split <;> rfl
  intro i
  have h : (fun x => (if c x then p x else q x).get i) =
      (fun x => if c x then (p x).get i else (q x).get i) := by funext x;split <;> rfl
  rw [h]
  exact .branch e (a.coeff i) (b.coeff i)

theorem trim (a : Tracked w l p) (s : SignAccess) (d : Dictionary w l) :
    Tracked w l (fun x => (p x).trim) :=
  ⟨a.degree s,fun i => Pieces.branch ((a.degree s).test (i ≤ ·)) (a.coeff i) (Coef.fixed d 0)⟩

theorem step (a : Tracked w l p) (b : Tracked w l q) (s : SignAccess) (d : Dictionary w l) :
    Tracked w l (fun x => (p x).step (q x)) :=
  (a.sub ((mon d ((a.degree s).pair (b.degree s) (· - ·))
    (Coef.mul (a.lead s) (Coef.inv (b.lead s)))).mul d b)).trim s d

theorem loop (a : Tracked w l p) (b : Tracked w l q) (s : SignAccess)
    (d : Dictionary w l) (n : Nat) :
    Tracked w l (fun x => Code.divLoop (q x) n (p x)) := by
  induction n generalizing p with
  | zero => exact a
  | succ n ih =>
    have u := (a.index s).test (· = none)
    have v := (b.index s).test (· = none)
    have e := ((a.degree s).pair (b.degree s) Prod.mk).test (fun z => z.1 < z.2)
    exact branch (u.or (v.or e)) a (ih (a.step b s d))

theorem rem (a : Tracked w l p) (b : Tracked w l q) (s : SignAccess) (d : Dictionary w l) :
    Tracked w l (fun x => (p x).rem (q x)) :=
  (use a.cap (fun x n => Code.divLoop (q x) (n+1) (p x)) (fun _ => a.loop b s d _)).trim s d

theorem probe (a : Tracked w l p) (b : Tracked w l q) (s : SignAccess) (d : Dictionary w l) :
    Tracked w l (fun x => Sentence.probe (p x) (q x)) := by
  have u := a.mul d b
  exact branch ((u.degree s).test (· = 0)) u (u.mul d (u.deriv d))

theorem sgn (a : Tracked w l p) (s : SignAccess) :
    Known w (fun x => Code.sgn (p x).lead) :=
  (Coef.sign (a.lead s) s).map (fun t => if t == .lt then -1 else if t == .eq then 0 else 1)

theorem left (a : Tracked w l p) (s : SignAccess) :
    Known w (fun x => (p x).left) :=
  (a.degree s).pair (a.sgn s) (fun n v => (-1:SignType)^n*v)

theorem chain {f : Code → A} (ok : ∀ {p : X → Code}, Tracked w l p → Known w (fun x => f (p x)))
    (a : Tracked w l p) (b : Tracked w l q) (s : SignAccess) (d : Dictionary w l) (n : Nat) :
    Known w (fun x => (Code.chain n (p x) (q x)).map f) := by
  induction n generalizing p q with
  | zero => exact Known.const []
  | succ n ih =>
    have e := (a.index s).test (· = none)
    apply (Known.branch e (Known.const [])
      ((ok a).pair (ih b ((a.neg d).rem b s d)) List.cons)).change
    intro x
    rw [Code.chain]
    split <;> rfl

theorem sturm {f : Code → A} (ok : ∀ {p : X → Code}, Tracked w l p → Known w (fun x => f (p x)))
    (a : Tracked w l p) (b : Tracked w l q) (s : SignAccess) (d : Dictionary w l) :
    Known w (fun x => (Code.sturm (p x) (q x)).map f) :=
  b.cap.use (fun x n => (Code.chain (n+2) (p x) (q x)).map f) (fun _ => chain ok a b s d _)

theorem query (a : Tracked w l p) (b : Tracked w l q) (s : SignAccess) (d : Dictionary w l) :
    Known w (fun x => Code.query (p x) (q x)) := by
  have v := (a.deriv d).mul d b
  have lhs := sturm (f:=Code.left) (fun h => h.left s) a v s d
  have rhs := sturm (f:=Code.right) (fun h => h.sgn s) a v s d
  exact lhs.pair rhs (fun u z => (u.signVariations : ℤ) - (z.signVariations : ℤ))

end Tracked
end Bloom.Search.Binary.Turn
