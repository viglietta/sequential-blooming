import Bloom.CertFixed

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

inductive Expr (I : Type) where
  | input : I → Expr I
  | integer : Int → Expr I
  | neg : Expr I → Expr I
  | add : Expr I → Expr I → Expr I
  | sub : Expr I → Expr I → Expr I
  | mul : Expr I → Expr I → Expr I
  | div : Expr I → Expr I → Expr I
  | sqrt : Expr I → Expr I

variable {I : Type}

def Brackets (b : I → Box) (t : I → K) : Prop := ∀ i, (b i).Holds (t i * (grid : K))

namespace Expr

instance (n : Nat) : OfNat (Expr I) n := ⟨integer n⟩
instance : Neg (Expr I) := ⟨neg⟩
instance : Add (Expr I) := ⟨add⟩
instance : Sub (Expr I) := ⟨sub⟩
instance : Mul (Expr I) := ⟨mul⟩
instance : Div (Expr I) := ⟨div⟩

def box (b : I → Box) : Expr I → Fixed
  | .input i => ⟨b i,true⟩
  | .integer n => .integer n
  | .neg a => (box b a).neg
  | .add a c => (box b a).add (box b c)
  | .sub a c => (box b a).sub (box b c)
  | .mul a c => (box b a).mul (box b c)
  | .div a c => (box b a).mul (box b c).inv
  | .sqrt a => (box b a).sqrt

def eval (s : Root K) (t : I → K) : Expr I → K
  | .input i => t i
  | .integer n => (n : K)
  | .neg a => -(eval s t a)
  | .add a c => eval s t a + eval s t c
  | .sub a c => eval s t a - eval s t c
  | .mul a c => eval s t a * eval s t c
  | .div a c => eval s t a / eval s t c
  | .sqrt a => s.sqrt (eval s t a)

def positive (b : I → Box) (e : Expr I) : Bool :=
  (box b e).ok && (box b e).val.positive

variable {b : I → Box} {t : I → K}

theorem sound (s : Root K) (h : Brackets b t) (e : Expr I) :
    (box b e).Holds (eval s t e) := by
  induction e with
  | input i => exact fun _ => h i
  | integer n => exact Fixed.holds_integer n
  | neg _ ha => exact ha.neg
  | add _ _ ha hc => exact ha.add hc
  | sub _ _ ha hc => exact ha.sub hc
  | mul _ _ ha hc => exact ha.mul hc
  | div _ _ ha hc =>
    rw [eval, Field.div_eq_mul_inv]
    exact ha.mul hc.inv
  | sqrt _ ha => exact ha.sqrt s

theorem pos (s : Root K) (h : Brackets b t) {e : Expr I} (ok : positive b e = true) :
    0 < eval s t e := by
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact (sound s h e).pos l r

section evaluation
variable (s : Root K) (t : I → K)

def point (v : V (Expr I)) : V K := ⟨eval s t v.x,eval s t v.y,eval s t v.z⟩

def row (a : Row (Expr I)) : Row K :=
  ⟨point s t a.x,point s t a.y,point s t a.p,point s t a.q,point s t a.r,a.tail.map (point s t)⟩

def window (a : Window (Expr I)) : Window K :=
  ⟨row s t a.row,point s t a.old,point s t a.axis,point s t a.direction⟩

omit [LT K] [LawfulOrderLT K] [OrderedRing K] [IsLinearOrder K] in
theorem edges (a : Row (Expr I)) :
    (row s t a).edges = a.edges.map fun e => (point s t e.1,point s t e.2) := by
  have aux (x y : List (V (Expr I))) :
      (x.map (point s t)).zip (y.map (point s t)) =
        (x.zip y).map fun e => (point s t e.1,point s t e.2) := by
    induction x generalizing y with
    | nil => simp
    | cons x xs ih => cases y <;> simp [ih]
  simp only [Row.edges, row, ← aux, List.map_cons, List.map_append, List.map_nil]
end evaluation

end Expr
end Bloom.Cert
