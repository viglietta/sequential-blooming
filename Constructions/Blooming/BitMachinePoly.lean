import Blooming.BitMachineSturm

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

def Poly (w : X → Word) (l : X → List ℚ) (p : X → Polynomial ℝ) :=
  ∃ q : X → Code, Tracked w l q ∧ ∀ x, (q x).Rep (p x)

namespace Poly
variable {p q : X → Polynomial ℝ}

theorem change (a : Poly w l p) (e : ∀ x, p x = q x) : Poly w l q := (funext e) ▸ a

theorem ofInput {f : X → P} (d : Dictionary w l) (h : ∀ x, (f x).deg ≤ 16)
    (v : ∀ i, i ≤ 16 → Scalar w (fun x => (f x).code.get i) l) :
    Poly w l (fun x => (f x).poly) := by
  let c (x : X) : Code := ⟨16,fun i => if i ≤ 16 then (f x).code.get i else .rat 0⟩
  refine ⟨c,⟨Known.const 16,?_⟩,?_⟩
  · intro i
    unfold c
    by_cases e : i ≤ 16
    · simp only [e,ite_true]
      exact .leaf (v _ e)
    simp only [e,ite_false]
    exact Coef.fixed d 0
  intro x
  have r := (f x).degree.trans (h x)
  refine ⟨r,fun i => ?_⟩
  dsimp only [c]
  split
  · exact (f x).rep.eq i
  next e => simp [K.val,coeff_eq_zero_of_natDegree_lt (show (f x).poly.natDegree < i from
    lt_of_le_of_lt r (lt_of_not_ge e))]

theorem one (d : Dictionary w l) : Poly w l (fun _ => 1) := by
  refine ⟨fun _ => .one,⟨Known.const 0,fun i => ?_⟩,fun _ => Code.rep_one⟩
  exact Pieces.branch (Can.const (i = 0)) (Coef.fixed d 1) (Coef.fixed d 0)

theorem indet (d : Dictionary w l) : Poly w l (fun _ => Polynomial.X) :=
  ⟨fun _ => .Xcode,Tracked.mon d (Known.const 1) (Coef.fixed d 1),fun _ => Code.rep_X⟩

theorem sub (a : Poly w l p) (b : Poly w l q) : Poly w l (fun x => p x - q x) := by
  obtain ⟨u,r,f⟩ := a
  obtain ⟨v,t,g⟩ := b
  exact ⟨_,r.sub t,fun x => (f x).sub (g x)⟩

theorem neg (a : Poly w l p) (d : Dictionary w l) : Poly w l (fun x => -p x) := by
  obtain ⟨u,r,f⟩ := a
  exact ⟨_,r.neg d,fun x => (f x).neg⟩

theorem mul (a : Poly w l p) (b : Poly w l q) (d : Dictionary w l) :
    Poly w l (fun x => p x * q x) := by
  obtain ⟨u,r,f⟩ := a
  obtain ⟨v,t,g⟩ := b
  exact ⟨_,r.mul d t,fun x => (f x).mul (g x)⟩

theorem rem (a : Poly w l p) (b : Poly w l q) (s : SignAccess) (d : Dictionary w l) :
    Poly w l (fun x => p x % q x) := by
  obtain ⟨u,r,f⟩ := a
  obtain ⟨v,t,g⟩ := b
  exact ⟨_,r.rem t s d,fun x => (f x).rem (g x)⟩

theorem nonzero (a : Poly w l p) (s : SignAccess) : Can w (fun x => p x ≠ 0) := by
  obtain ⟨u,r,f⟩ := a
  exact ((r.index s).test (· = none)).not.change fun x => not_congr (f x).zero

theorem query (a : Poly w l p) (b : Poly w l q) (s : SignAccess) (d : Dictionary w l) :
    Known w (fun x => Formula.query (p x) (q x)) := by
  obtain ⟨u,r,f⟩ := a
  obtain ⟨v,t,g⟩ := b
  exact (r.query t s d).change fun x => (f x).query (g x)

theorem probe (a : Poly w l p) (b : Poly w l q) (s : SignAccess) (d : Dictionary w l) :
    Poly w l (fun x => rootProbe (p x) (q x)) := by
  obtain ⟨u,r,f⟩ := a
  obtain ⟨v,t,g⟩ := b
  exact ⟨_,r.probe t s d,fun x => Sentence.probe_rep (f x) (g x)⟩

end Poly
end
end Bloom.Search.Binary.Turn
