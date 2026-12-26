import Blooming.RadicalBitsRational

namespace Bloom.Search.RealSpace.Radical.Bits

def Narrow (u : Nat) (q : ℚ) := q.num.natAbs < 2^u ∧ q.den < 2^u
def FitsList (u : Nat) (s : List ℚ) := ∀ q ∈ s, Narrow u q
def Low (u d : Nat) (a : Expr) := a.Small u ∧ a.depth ≤ d
def Low3 (u d : Nat) (a : Triple) := Low u d a.pos ∧ Low u d a.neg ∧ Low u d a.den

variable {u d e : Nat} {a b y n : Expr} {p q r t : Triple}

theorem Low.up (h : Low u d a) (f : d ≤ e) : Low u e a := ⟨h.1,h.2.trans f⟩
theorem Low3.up (h : Low3 u d p) (f : d ≤ e) : Low3 u e p :=
  ⟨h.1.up f,h.2.1.up f,h.2.2.up f⟩

theorem Low.op {m : Bool} (x : Low u d a) (z : Low u d b) :
    Low u (d+1) (.op m a b) := ⟨⟨x.1,z.1⟩,Nat.succ_le_succ (max_le x.2 z.2)⟩

theorem Low.cond (x : Low u d a) (z : Low u d b) (s : Low u d y) (k : Low u d n) :
    Low u (d+1) (.cond a b y n) :=
  ⟨⟨x.1,z.1,s.1,k.1⟩,Nat.succ_le_succ (max_le (max_le x.2 z.2) (max_le s.2 k.2))⟩

theorem Low3.neg (x : Low3 u d p) : Low3 u d p.negated :=
  ⟨x.2.1,x.1,x.2.2⟩
theorem Low3.add (x : Low3 u d p) (z : Low3 u d q) : Low3 u (d+2) (p.add q) :=
  ⟨(x.1.op z.2.2).op (x.2.2.op z.1),(x.2.1.op z.2.2).op (x.2.2.op z.2.1),
   (x.2.2.op z.2.2).up (Nat.le_succ _)⟩
theorem Low3.mul (x : Low3 u d p) (z : Low3 u d q) : Low3 u (d+2) (p.mul q) :=
  ⟨(x.1.op z.1).op (x.2.1.op z.2.1),(x.2.1.op z.1).op (x.1.op z.2.1),
   (x.2.2.op z.2.2).up (Nat.le_succ _)⟩
theorem Low3.select (c : Low3 u d p) (l : Low3 u d q) (z : Low3 u d r)
    (h : Low3 u d t) : Low3 u (d+2) (Triple.select p q r t) := by
  have s {a b y : Expr} (x : Low u d a) (v : Low u d b) (w : Low u d y) :=
    (c.1.up (Nat.le_succ _)).cond (c.2.1.up (Nat.le_succ _))
      (c.2.1.cond c.1 v x) (w.up (Nat.le_succ _))
  exact ⟨s l.1 z.1 h.1,s l.2.1 z.2.1 h.2.1,s l.2.2 z.2.2 h.2.2⟩

theorem Low3.positive (x : Low3 u d p) (w : 0 < u) : Low u (d+1) p.positive :=
  x.1.cond x.2.1 ⟨show 0 < 2^u from by positivity,Nat.zero_le _⟩
    ⟨Nat.one_lt_two_pow w.ne',Nat.zero_le _⟩

theorem narrow_allowed {s : List ℚ} (w : 0 < u) (f : FitsList u s) {x : ℚ}
    (h : Allowed s x) : Narrow u x := by
  have t : 1 < 2^u := Nat.one_lt_two_pow w.ne'
  simp only [Allowed,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|m
  · exact ⟨t,t⟩
  · exact ⟨lt_trans (by decide : 0 < 1) t,t⟩
  · exact ⟨t,t⟩
  · exact f _ m

theorem low_encode {s : List ℚ} (w : 0 < u) (f : FitsList u s) {c : Code}
    (h : c.Uses s) : Low3 u (2*c.depth) (encode c) := by
  induction c with
  | lit x =>
    obtain ⟨p,q⟩ := narrow_allowed w f h
    exact ⟨⟨show x.num.toNat < 2^u from by omega, Nat.zero_le _⟩,
      ⟨show (-x.num).toNat < 2^u from by omega,Nat.zero_le _⟩,⟨q,Nat.zero_le _⟩⟩
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    rw [Code.depth,Nat.mul_succ]
    have x := (ha h.1).up (Nat.mul_le_mul_left _ (le_max_left a.depth b.depth))
    have z := (hb h.2).up (Nat.mul_le_mul_left _ (le_max_right a.depth b.depth))
    first | exact x.add z | exact x.add z.neg | exact x.mul z
  | choose a b y n ha hb hy hn =>
    rw [Code.depth,Nat.mul_succ]
    exact ((ha h.1).up (by omega)).select ((hb h.2.1).up (by omega))
      ((hy h.2.2.1).up (by omega)) ((hn h.2.2.2).up (by omega))

end Bloom.Search.RealSpace.Radical.Bits
