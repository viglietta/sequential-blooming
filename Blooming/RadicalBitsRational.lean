import Blooming.RadicalBitsNat

namespace Bloom.Search.RealSpace.Radical.Bits

structure Triple where
  pos : Expr
  neg : Expr
  den : Expr

namespace Triple
def val (x : Triple) : ℚ := (x.pos.val - (x.neg.val : ℚ)) / x.den.val
def Good (x : Triple) (q : ℚ) := 0 < x.den.val ∧ x.val = q

def lit (q : ℚ) : Triple := ⟨.lit q.num.toNat,.lit (-q.num).toNat,.lit q.den⟩
def negated (x : Triple) : Triple := ⟨x.neg,x.pos,x.den⟩
def add (x y : Triple) : Triple :=
  ⟨.op false (.op true x.pos y.den) (.op true x.den y.pos),
   .op false (.op true x.neg y.den) (.op true x.den y.neg),
   .op true x.den y.den⟩
def mul (x y : Triple) : Triple :=
  ⟨.op false (.op true x.pos y.pos) (.op true x.neg y.neg),
   .op false (.op true x.neg y.pos) (.op true x.pos y.neg),
   .op true x.den y.den⟩
def select (c l z h : Triple) : Triple :=
  let f (u v t : Expr) := Expr.cond c.pos c.neg (.cond c.neg c.pos v u) t
  ⟨f l.pos z.pos h.pos, f l.neg z.neg h.neg, f l.den z.den h.den⟩
def positive (x : Triple) := Expr.cond x.pos x.neg (.lit 0) (.lit 1)

variable {x y c l z h : Triple} {p q a b d e : ℚ}

theorem lit_ok (q) : (lit q).Good q := by
  refine ⟨q.den_pos,?_⟩
  have v := congrArg (fun z : ℤ => (z:ℚ)) (Int.toNat_sub_toNat_neg q.num)
  simp only [Int.cast_sub,Int.cast_natCast] at v
  simp only [val,lit,Expr.val,v,Rat.num_div_den]

theorem Good.neg (hx : x.Good p) : x.negated.Good (-p) := by
  refine ⟨hx.1,?_⟩
  rw [← hx.2]
  simp only [val,negated]
  ring

theorem Good.add (hx : x.Good p) (hy : y.Good q) : (x.add y).Good (p+q) := by
  refine ⟨Nat.mul_pos hx.1 hy.1,?_⟩
  have a : (x.den.val : ℚ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have b : (y.den.val : ℚ) ≠ 0 := by exact_mod_cast hy.1.ne'
  rw [← hx.2,← hy.2]
  simp only [val,Triple.add,Expr.val,ite_true,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_add]
  rw [div_add_div _ _ a b]
  ring

theorem Good.mul (hx : x.Good p) (hy : y.Good q) : (x.mul y).Good (p*q) := by
  refine ⟨Nat.mul_pos hx.1 hy.1,?_⟩
  rw [← hx.2,← hy.2]
  simp only [val,Triple.mul,Expr.val,ite_true,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_add]
  rw [div_mul_div_comm]
  ring

theorem Good.lt (hx : x.Good p) : p < 0 ↔ x.pos.val < x.neg.val := by
  rw [← hx.2,val,div_lt_iff₀ (by exact_mod_cast hx.1),zero_mul,sub_neg]
  exact_mod_cast Iff.rfl

theorem Good.gt (hx : x.Good p) : 0 < p ↔ x.neg.val < x.pos.val := by
  rw [← hx.2,val,lt_div_iff₀ (by exact_mod_cast hx.1),zero_mul,sub_pos]
  exact_mod_cast Iff.rfl

theorem Good.select (hc : c.Good a) (hl : l.Good b) (hz : z.Good d) (hh : h.Good e) :
    (select c l z h).Good (branch a b d e) := by
  rcases lt_trichotomy a 0 with w|w|w
  · have r := hc.lt.mp w
    simp only [branch,w,ite_true]
    simpa only [Good,val,Triple.select,Expr.val,r.le,ite_true,r.not_ge,ite_false] using hl
  · have r : c.pos.val = c.neg.val := by
      have u := hc.lt
      have v := hc.gt
      rw [w] at u v
      exact Nat.le_antisymm (le_of_not_gt (fun s => (lt_irrefl _) (v.mpr s)))
        (le_of_not_gt (fun s => (lt_irrefl _) (u.mpr s)))
    rw [w]
    simp only [branch,lt_self_iff_false,ite_false,ite_true]
    simpa only [Good,val,Triple.select,Expr.val,r,le_refl,ite_true] using hz
  · have r := hc.gt.mp w
    simp only [branch,w.not_gt,w.ne',ite_false]
    simpa only [Good,val,Triple.select,Expr.val,r.not_ge,ite_false] using hh

theorem Good.positive (hx : x.Good p) :
    x.positive.val.testBit 0 = decide (0 < p) := by
  by_cases e : x.pos.val ≤ x.neg.val
  · simp [Triple.positive,Expr.val,e,show ¬0 < p from fun h => e.not_gt (hx.gt.mp h)]
  · simp [Triple.positive,Expr.val,e,hx.gt.mpr (lt_of_not_ge e)]

end Triple

def encode : Code → Triple
  | .lit q => .lit q
  | .add a b => (encode a).add (encode b)
  | .sub a b => (encode a).add (encode b).negated
  | .mul a b => (encode a).mul (encode b)
  | .choose c l z h => .select (encode c) (encode l) (encode z) (encode h)

theorem encode_ok (c : Code) : (encode c).Good c.run := by
  induction c with
  | lit => exact Triple.lit_ok _
  | add _ _ x y => exact x.add y
  | sub _ _ x y => rw [Code.run,sub_eq_add_neg];exact x.add y.neg
  | mul _ _ x y => exact x.mul y
  | choose _ _ _ _ t x y z => exact t.select x y z

end Bloom.Search.RealSpace.Radical.Bits
