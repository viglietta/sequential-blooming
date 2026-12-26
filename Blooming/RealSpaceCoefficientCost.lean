import Blooming.RealSpaceProjectionCost

namespace Bloom.Search.RealSpace.Budget
variable {n : Nat} {r : Packet n} {k l c : Nat} {a b : Code}

def Coeff (r : Packet n) (x : Code) (h c : Nat) :=
  ∀ i ≤ c, Scalar r (x.get i) h

namespace Coeff

theorem up (h : Coeff r a k c) (e : k ≤ l) : Coeff r a l c :=
  fun i hi => (h i hi).up e

theorem lower (h : Coeff r a k c) (e : l ≤ c) : Coeff r a k l :=
  fun i hi => h i (hi.trans e)

theorem zero : Coeff r Code.zero k c := by
  intro i _
  simp only [Code.zero,Code.const,ite_self]
  exact Scalar.zero

theorem one : Coeff r Code.one k c := by
  intro i _
  simp only [Code.one,Code.const]
  split
  · exact Scalar.one
  exact Scalar.zero

theorem mon (i : Nat) {x : K} (h : Scalar r x k) : Coeff r (Code.mon i x) k c := by
  intro j _
  simp only [Code.mon]
  split
  · exact h
  exact Scalar.zero

theorem X : Coeff r Code.Xcode k c := mon 1 Scalar.one
theorem add (h : Coeff r a k c) (g : Coeff r b k c) : Coeff r (a.add b) (k+1) c :=
  fun i hi => (h i hi).add (g i hi)
theorem sub (h : Coeff r a k c) (g : Coeff r b k c) : Coeff r (a.sub b) (k+1) c :=
  fun i hi => (h i hi).sub (g i hi)
theorem neg (h : Coeff r a k c) : Coeff r a.neg (k+1) c := zero.sub h

private theorem sum {f : Nat → K} (j : Nat) (h : ∀ i < j, Scalar r (f i) k) :
    Scalar r (Code.sum f j) (k+j) := by
  induction j with
  | zero => exact .zero
  | succ j ih =>
    exact (ih (fun i hi => h i (by omega))).add ((h j (by omega)).up (by omega))

theorem mul (h : Coeff r a k c) (g : Coeff r b k c) (u : c ≤ 512) :
    Coeff r (a.mul b) (k+514) c := by
  intro i hi
  apply Scalar.up (k:=k+1+(i+1))
  · apply sum
    exact fun j hj => (h j (by omega)).mul (g (i-j) (by omega))
  omega

theorem deriv (h : Coeff r a k (c+1)) (e : c+1 ≤ 512) :
    Coeff r a.deriv (k+1) c := by
  intro i hi
  have l : Literal r ((i:ℚ)+1) := .inr (.inl ⟨i+1,by omega,by simp⟩)
  exact (h (i+1) (by omega)).mul (.rat l)
end Coeff

theorem expr_cost {p : P} (h : Expr r p k) : Coeff r p.code (514*k) 512 := by
  induction p generalizing k with
  | c x =>
    intro i _
    simp only [P.code,Code.const]
    split
    · exact Scalar.up (k:=k) h (by omega)
    exact .zero
  | T => exact Coeff.X
  | add a b u v =>
    simp only [Expr] at h
    exact ((u h.2.1).add (v h.2.2)).up (by omega)
  | sub a b u v =>
    simp only [Expr] at h
    exact ((u h.2.1).sub (v h.2.2)).up (by omega)
  | mul a b u v =>
    simp only [Expr] at h
    exact ((u h.2.1).mul (v h.2.2) (by decide)).up (by omega)

theorem cap (p : P) : p.code.cap = p.deg := by
  induction p <;> simp [P.code,P.deg,Code.const,Code.Xcode,Code.mon,Code.add,
    Code.sub,Code.mul, *]

def inputHeight (n : Nat) := 514*(24+16*n)
def inputOK (r : Packet n) (p : P) :=
  p.code.cap ≤ 16 ∧ Coeff r p.code (inputHeight n) 512

theorem input (m : Mode) (s : Pose n) (i : Fin n) {xs : List Test}
    (h : xs ∈ systems r m s i) (u : Test) (hu : u ∈ xs) :
    u.gate.length ≤ 14 ∧ inputOK r u.value ∧ ∀ a ∈ u.gate, inputOK r a.2 := by
  obtain ⟨d,l,g⟩ := generated m s i h u hu
  obtain ⟨p,q⟩ := ((bounds r m s i).2 xs h).2 u hu
  exact ⟨l,⟨by rw [cap];exact p,expr_cost d⟩,
    fun a ha => ⟨by rw [cap]; exact q a ha,expr_cost (g a ha)⟩⟩

end Bloom.Search.RealSpace.Budget
