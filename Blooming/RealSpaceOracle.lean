import Blooming.RealSpaceCoefficientCost

namespace Bloom.Search.RealSpace.Budget
open Polynomial

abbrev Ask := K → Ordering
def Exact {n : Nat} (r : Packet n) (h : Nat) (ask : Ask) :=
  ∀ x, Scalar r x h → ask x = x.sign

def idx (f : Ask) (a : Code) :=
  ((List.range (a.cap+1)).filter fun i => !(f (a.get i) == .eq)).max?
def deg (f : Ask) (a : Code) := (idx f a).getD 0
def lead (f : Ask) (a : Code) := a.get (deg f a)
def shrinkCode (f : Ask) (a : Code) : Code :=
  let k := deg f a
  ⟨k,fun i => if i ≤ k then a.get i else .rat 0⟩
def shift (f : Ask) (a b : Code) :=
  let m := Code.mon (deg f a-deg f b) ((lead f a).mul (lead f b).inv)
  shrinkCode f (a.sub (m.mul b))
def divLoop (f : Ask) (b : Code) : Nat → Code → Code
  | 0, a => a
  | k+1, a =>
    if idx f a = none ∨ idx f b = none ∨ deg f a < deg f b then a
    else divLoop f b k (shift f a b)
def rem (f : Ask) (a b : Code) := shrinkCode f (divLoop f b (a.cap+1) a)

def signAt (f : Ask) (x : K) : SignType :=
  if f x == .lt then -1 else if f x == .eq then 0 else 1
def left (f : Ask) (x : Code) := (-1:SignType) ^ deg f x * signAt f (lead f x)
def right (f : Ask) (x : Code) := signAt f (lead f x)

def chain (f : Ask) : Nat → Code → Code → List Code
  | 0, _, _ => []
  | k+1, p, q =>
    if idx f p = none then [] else p :: chain f k q (rem f p.neg q)

def query (f : Ask) (p q : Code) : ℤ :=
  let b := p.deriv.mul q
  let seq := chain f (b.cap+2) p b
  ((seq.map (left f)).signVariations : ℤ) - ((seq.map (right f)).signVariations : ℤ)

def factors (f : Ask) : Sentence → List Code
  | .pos p => if idx f p = none then [] else [p]
  | .conj a b => factors f a ++ factors f b
  | .neg a => factors f a

def list (f : Ask) (u : Sentence) :=
  Code.Xcode :: (Code.Xcode.sub .one) :: factors f u

def probe (f : Ask) (p q : Code) :=
  let b := p.mul q
  if deg f b = 0 then b else b.mul b.deriv

def applyTo (f : Ask) (h : Code) : Sentence → (Code → ℤ) → Code → ℤ
  | .pos p, H, q => H (rem f (p.mul q) h) + H (rem f ((p.mul p).mul q) h)
  | .conj a b, H, q => applyTo f h b (applyTo f h a H) q
  | .neg a, H, q => a.weight * H q - applyTo f h a H q

def solveAt (f : Ask) (a : Sentence) : Bool :=
  (list f a).any fun p => (list f a).any fun q =>
    let h := probe f p q
    decide (0 < applyTo f h a.clocked (query f h) Code.one)

structure Box {n : Nat} (r : Packet n) (a : Code) (k d c : Nat) : Prop where
  small : a.cap ≤ d
  ok : Coeff r a k c
  correct : ∃ p, a.Rep p

variable {n : Nat} {r : Packet n} {k l c d e h : Nat} {a b : Code} {f : Ask}
namespace Box

theorem up (x : Box r a k d c) (u : k ≤ l) (v : d ≤ e) : Box r a l e c :=
  ⟨x.small.trans v,x.ok.up u,x.correct⟩
theorem lower (x : Box r a k d c) (v : e ≤ c) : Box r a k d e :=
  ⟨x.small,x.ok.lower v,x.correct⟩
theorem deg_le (x : Box r a k d c) : a.degree ≤ d := by
  obtain ⟨_,p⟩ := x.correct
  rw [p.degree]
  exact p.bound.trans x.small

theorem neg (x : Box r a k d c) : Box r a.neg (k+1) d c := by
  obtain ⟨_,p⟩ := x.correct
  exact ⟨by simpa [Code.neg,Code.sub,Code.zero,Code.const] using x.small,
    x.ok.neg,_,p.neg⟩

theorem mul (x : Box r a k d c) (y : Box r b k e c) (v : c ≤ 512) :
    Box r (a.mul b) (k+514) (d+e) c := by
  obtain ⟨_,p⟩ := x.correct
  obtain ⟨_,q⟩ := y.correct
  exact ⟨Nat.add_le_add x.small y.small,x.ok.mul y.ok v,_,p.mul q⟩
theorem deriv (x : Box r a k d (c+1)) (v : c+1 ≤ 512) :
    Box r a.deriv (k+1) (d-1) c := by
  obtain ⟨_,p⟩ := x.correct
  exact ⟨Nat.sub_le_sub_right x.small _,x.ok.deriv v,_,p.deriv⟩

theorem index (x : Box r a k d c) (oracle : Exact r h f) (hk : k ≤ h) (u : d ≤ c) :
    idx f a = a.index := by
  unfold idx Code.index Code.support
  apply congrArg List.max?
  apply List.filter_congr
  intro i hi
  have e : i ≤ c := (Nat.le_of_lt_succ (List.mem_range.mp hi)).trans (x.small.trans u)
  rw [oracle _ ((x.ok i e).up hk)]
  rfl

theorem degree (x : Box r a k d c) (oracle : Exact r h f) (hk : k ≤ h) (u : d ≤ c) :
    deg f a = a.degree := by rw [deg,x.index oracle hk u,Code.degree]

end Box
end Bloom.Search.RealSpace.Budget
