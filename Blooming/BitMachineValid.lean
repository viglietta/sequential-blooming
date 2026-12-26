import Blooming.BitMachinePoly

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)
open Radical.Uniform (Scalar Dictionary)
variable {A B C X Y : Type} {w : X → Word} {v : Y → Word} {l : X → List ℚ}
open Polynomial
noncomputable section

inductive Valid (w : X → Word) (l : X → List ℚ) : (X → Formula) → Prop
  | pos {p} : Poly w l p → Valid w l (fun x => .pos (p x))
  | conj {a b} : Valid w l a → Valid w l b → Valid w l (fun x => .conj (a x) (b x))
  | neg {a} : Valid w l a → Valid w l (fun x => .neg (a x))
  | branch {c : X → Prop} [DecidablePred c] {a b} :
    Can w c → Valid w l a → Valid w l b → Valid w l (fun x => if c x then a x else b x)

namespace Valid
variable {u v : X → Formula} {p q : X → Polynomial ℝ}

theorem change (a : Valid w l u) (h : ∀ x, u x = v x) : Valid w l v := (funext h) ▸ a

theorem weight (a : Valid w l u) : Known w (fun x => (u x).weight) := by
  induction a with
  | pos => exact Known.const 2
  | conj _ _ l r => exact l.pair r (· * ·)
  | neg _ i => exact i
  | branch c _ _ l r =>
    apply (Known.branch c l r).change
    intro x
    dsimp only
    split <;> rfl

def Handler (w : X → Word) (l : X → List ℚ) (H : X → Polynomial ℝ → ℤ) :=
  ∀ q, Poly w l q → Known w (fun x => H x (q x))

theorem applyTo (a : Valid w l u) (s : SignAccess) (d : Dictionary w l)
    (b : Poly w l p) {H : X → Polynomial ℝ → ℤ} (g : Handler w l H) :
    Handler w l (fun x => (u x).applyTo (p x) (H x)) := by
  induction a generalizing H with
  | pos v =>
    intro q r
    have l := g _ ((v.mul r d).rem b s d)
    have z := g _ (((v.mul v d).mul r d).rem b s d)
    exact l.pair z (· + ·)
  | conj _ _ x y => exact y (x g)
  | neg a ih =>
    intro q r
    exact (a.weight.pair (g _ r) (· * ·)).pair (ih g _ r) (· - ·)
  | branch c _ _ u v =>
    intro q r
    apply (Known.branch c (u g _ r) (v g _ r)).change
    intro x
    dsimp only
    split <;> rfl

theorem positive (a : Valid w l u) (s : SignAccess) (d : Dictionary w l)
    (b : Poly w l p) :
    Can w (fun x => ∃ z ∈ (p x).roots.toFinset, (u x).run z) := by
  have h : Handler w l (fun x => Formula.query (p x)) := fun _ t => b.query t s d
  have r := a.applyTo s d b h _ (Poly.one d)
  exact (r.test (0 < ·)).change (fun x => Formula.count_pos ..)

theorem clocked (a : Valid w l u) (d : Dictionary w l) :
    Valid w l (fun x => (u x).clocked) :=
  .conj (.conj (.neg (.pos ((Poly.indet d).neg d)))
    (.neg (.pos ((Poly.indet d).sub (Poly.one d))))) a

theorem testRoots (a : Valid w l u) (s : SignAccess) (d : Dictionary w l)
    (b : Poly w l p) :
    Can w (fun x => ∃ z ∈ (p x).roots.toFinset, z ∈ Set.Icc (0:ℝ) 1 ∧ (u x).run z) :=
  ((a.clocked d).positive s d b).change (fun x => by simp only [Formula.clocked_ok])

end Valid
end
end Bloom.Search.Binary.Turn
