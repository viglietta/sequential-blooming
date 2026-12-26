import Blooming.RealSpaceSeq

namespace Bloom.Search.RealSpace
open Polynomial

inductive Sentence
  | pos (p : Code)
  | conj (a b : Sentence)
  | neg (a : Sentence)

namespace Sentence
inductive Rep : Sentence → Formula → Prop
  | pos {a p} (h : Code.Rep a p) : Rep (.pos a) (.pos p)
  | conj {a b p q} (h : Rep a p) (g : Rep b q) : Rep (.conj a b) (.conj p q)
  | neg {a p} (h : Rep a p) : Rep (.neg a) (.neg p)

def factors : Sentence → List Code
  | .pos p => if p.index = none then [] else [p]
  | .conj a b => a.factors ++ b.factors
  | .neg a => a.factors

def weight : Sentence → ℤ
  | .pos _ => 2
  | .conj a b => a.weight * b.weight
  | .neg a => a.weight

def applyTo (h : Code) : Sentence → (Code → ℤ) → Code → ℤ
  | .pos p, H, q => H ((p.mul q).rem h) + H (((p.mul p).mul q).rem h)
  | .conj a b, H, q => b.applyTo h (a.applyTo h H) q
  | .neg a, H, q => a.weight * H q - a.applyTo h H q

def count (a : Sentence) (p : Code) := a.applyTo p (Code.query p) Code.one

def clocked (u : Sentence) :=
  conj (conj (neg (pos Code.Xcode.neg)) (neg (pos (Code.Xcode.sub .one)))) u
def list (u : Sentence) : List Code :=
  Code.Xcode :: (Code.Xcode.sub .one) :: u.factors

def probe (p q : Code) : Code :=
  let b := p.mul q
  if b.degree = 0 then b else b.mul b.deriv

def succeeds (u : Sentence) : Bool :=
  u.list.any fun p => u.list.any fun q =>
    decide (0 < count u.clocked (probe p q))

variable {a : Sentence} {u : Formula}

private theorem cat {xs ys zs ws} (l : List.Forall₂ Code.Rep xs ys)
    (r : List.Forall₂ Code.Rep zs ws) : List.Forall₂ Code.Rep (xs++zs) (ys++ws) := by
  induction l with
  | nil => exact r
  | cons e _ ih => exact .cons e ih

theorem Rep.factors (h : a.Rep u) : List.Forall₂ Code.Rep a.factors u.factors := by
  induction h with
  | pos e =>
    simp only [Sentence.factors,Formula.factors,e.zero]
    split
    · exact .nil
    exact .cons e .nil
  | conj _ _ ih jh => exact cat ih jh
  | neg _ ih => exact ih

theorem Rep.weight (h : a.Rep u) : a.weight = u.weight := by
  induction h with
  | pos => rfl
  | conj _ _ ih jh => exact congrArg₂ (· * ·) ih jh
  | neg _ ih => exact ih

theorem Rep.apply (h : a.Rep u) {c : Code} {p : ℝ[X]} (g : c.Rep p)
    (H : Code → ℤ) (J : ℝ[X] → ℤ) (e : ∀ {x y}, Code.Rep x y → H x = J y) :
    ∀ {x y}, Code.Rep x y → a.applyTo c H x = u.applyTo p J y := by
  induction h generalizing H J with
  | pos k =>
    intro x y v
    exact congrArg₂ (· + ·) (e ((k.mul v).rem g)) (e (((k.mul k).mul v).rem g))
  | conj _ _ ih jh => exact jh _ _ (ih _ _ e)
  | neg f ih =>
    intro x y v
    rw [applyTo,Formula.applyTo,f.weight,e v,ih _ _ e v]

theorem Rep.count (h : a.Rep u) {c : Code} {p : ℝ[X]} (g : c.Rep p) :
    a.count c = u.count p := h.apply g _ _ (fun x => g.query x) Code.rep_one

theorem Rep.clocked (h : a.Rep u) : a.clocked.Rep u.clocked :=
  .conj (.conj (.neg (.pos Code.rep_X.neg)) (.neg (.pos (Code.rep_X.sub Code.rep_one)))) h

theorem Rep.list (h : a.Rep u) : List.Forall₂ Code.Rep a.list u.list :=
  .cons Code.rep_X (.cons (Code.rep_X.sub Code.rep_one) h.factors)

theorem probe_rep {x y : Code} {p q : ℝ[X]} (h : x.Rep p) (g : y.Rep q) :
    (probe x y).Rep (rootProbe p q) := by
  simp only [probe,rootProbe,(h.mul g).degree]
  split
  · exact h.mul g
  exact (h.mul g).mul (h.mul g).deriv

private theorem any_eq {xs : List Code} {ys : List ℝ[X]} (h : List.Forall₂ Code.Rep xs ys)
    (f : Code → Bool) (g : ℝ[X] → Bool) (ok : ∀ {x p}, Code.Rep x p → f x = g p) :
    xs.any f = ys.any g := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [List.any_cons,ok e,ih]

theorem Rep.succeeds (h : a.Rep u) : a.succeeds = u.succeeds := by
  apply any_eq h.list
  intro x p l
  apply any_eq h.list
  intro y q r
  simp only [h.clocked.count (probe_rep l r)]

end Sentence
end Bloom.Search.RealSpace
