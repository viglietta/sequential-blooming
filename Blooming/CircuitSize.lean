import Blooming.Circuit
import Bloom.Digits
import Bloom.LogicScale
import Complexity.SATBounds
import Complexity.PolynomialBound

namespace Bloom.MachineGraph
open Complexity SAT ThreeSAT Bridge.Sim
open Digits (Expr)
variable {m n : Nat}

private theorem clause_size {u : Nat → Expr m} (hu : ∀ i, (u i).nodes = 1)
    (l : Clause) : (clauseE u l).nodes ≤ 3*l.length + 1 := by
  induction l with
  | nil => simp [clauseE,Expr.nodes]
  | cons a l ih =>
    have h : (litE u a).nodes ≤ 2 := by
      unfold litE
      split <;> simp [Expr.nodes, hu]
    simp only [clauseE, Expr.nodes, List.length_cons]
    omega

private theorem cnf_size {u : Nat → Expr m} (hu : ∀ i, (u i).nodes = 1)
    (F : CNF) : (cnfE u F).nodes ≤ 3*formulaSize F + 1 := by
  induction F with
  | nil => simp [cnfE,Expr.nodes,formulaSize]
  | cons a l ih =>
    have := clause_size hu a
    simp only [cnfE, Expr.nodes, formulaSize]
    omega

private theorem same_size {a b : Bank n}
    (ha : ∀ i, (a i).nodes = 1) (hb : ∀ i, (b i).nodes = 1) :
    (sameE a b).nodes = 10*n + 21 := by
  have count (l : List (Fin (n+2))) :
      (allE (fun i => eqE (a i) (b i)) l).nodes = 10*l.length + 1 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [allE,eqE,Expr.nodes,ha,hb,List.length_cons] at *
      omega
  unfold sameE
  rw [count,List.length_finRange]
  omega

private theorem special_size {a : Bank n} (ha : ∀ i, (a i).nodes = 1) (x : Node n) :
    (special a x).nodes = 10*n + 21 :=
  same_size ha (fun _ => rfl)

private theorem edge_size {a b : Bank n}
    (ha : ∀ i, (a i).nodes = 1) (hb : ∀ i, (b i).nodes = 1) (I F : CNF) :
    (edgeE I F a b).nodes ≤ 20*n + 73 + 3*formulaSize I + 3*formulaSize F := by
  have ra (i : Nat) : (readE a i).nodes = 1 := by
    unfold readE
    split <;> simp [ha, Expr.nodes]
  have rb (i : Nat) : (readE b i).nodes = 1 := by
    unfold readE
    split <;> simp [hb, Expr.nodes]
  have rab (i : Nat) : (if i < n then readE a i else readE b (i-n)).nodes = 1 := by
    split <;> simp [ra,rb]
  have hi := cnf_size rb I
  have hf := cnf_size (u := fun i => if i < n then readE a i else readE b (i-n)) rab F
  simp only [edgeE, Expr.nodes, special_size ha, special_size hb, plainE, ha, hb, ra]
  omega

theorem circuit_size (I F : CNF) (n : Nat) :
    (circuit I F n).nodes ≤ 70*n + 219 + 6*formulaSize I + 6*formulaSize F := by
  have a (i) : (left n i).nodes = 1 := rfl
  have b (i) : (right n i).nodes = 1 := rfl
  have first := edge_size a b I F
  have second := edge_size b a I F
  simp only [circuit, Expr.nodes, same_size a b, validE, special_size a, plainE, a]
  omega

theorem circuit_polynomial (M : Machine) (c k : Nat) :
    ∃ a b, ∀ w : Complexity.Word,
      let n := Bridge.Sim.size M (width c k w)
      let p := circuit (initFormula M c k w) (formula M c k w) n
      n + p.nodes + 1 ≤ powerBound a b w.length := by
  obtain ⟨a,b,hi⟩ := polyTime_output_length (Bridge.Sim.init_poly M c k)
  obtain ⟨d,e,hf⟩ := polyTime_output_length (Bridge.Sim.formula_poly M c k)
  have pn : PolynomialBound (fun l => Bridge.Sim.size M (powerBound c k l + 1)) :=
    (((PolynomialBound.constant 2).mul ((PolynomialBound.power c k).add
      (PolynomialBound.constant 1))).add (PolynomialBound.constant 1)).mul
        (PolynomialBound.constant (M.states+4))
  obtain ⟨u,v,uv⟩ := ((((PolynomialBound.constant 71).mul pn).add
      (PolynomialBound.constant 220)).add ((PolynomialBound.constant 6).mul
        (PolynomialBound.power a b))).add ((PolynomialBound.constant 6).mul
          (PolynomialBound.power d e))
  refine ⟨u,v,?_⟩
  intro w
  let n := Bridge.Sim.size M (width c k w)
  let I := initFormula M c k w
  let F := formula M c k w
  have ib := Nat.le_trans (SATBounds.formulaSize_le_encode_length I) (hi w)
  have fb := Nat.le_trans (SATBounds.formulaSize_le_encode_length F) (hf w)
  have bound : 71*n+220+6*powerBound a b w.length+6*powerBound d e w.length ≤
      powerBound u v w.length := uv _
  have expr := circuit_size I F n
  change n + (circuit I F n).nodes + 1 ≤ _
  omega

theorem test_polynomial (M : Machine) (c k : Nat) :
    ∃ a b, ∀ w : Complexity.Word,
      let n := Bridge.Sim.size M (width c k w)
      let p := circuit (initFormula M c k w) (formula M c k w) n
      let t := p.test (tagS n) (tagT n)
      let r := powerBound a b w.length
      p.nodes ≤ r ∧ Logic.N t ≤ r ∧
        Logic.K t < 2^r ∧ t.T < 2^r ∧ ∀ i, 0 < t.weight i ∧ t.weight i < 2^r := by
  obtain ⟨u,v,h⟩ := circuit_polynomial M c k
  obtain ⟨a,b,scale⟩ := (PolynomialBound.constant 20).mul (PolynomialBound.power u v)
  refine ⟨a,b,?_⟩
  intro w n p t r
  have h₀ : n + p.nodes + 1 ≤ powerBound u v w.length := h w
  have h₁ : 20 * powerBound u v w.length ≤ r := scale _
  have count : t.as.length ≤ 10*p.nodes + 2 := p.count _ _
  have le : 2^(4*(2*(n+2)+5*p.nodes+1)) ≤ 2^r :=
    Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hk,ht,hw⟩ := p.bits (tagS n) (tagT n)
  exact ⟨by omega,by unfold Logic.N; omega,Nat.lt_of_lt_of_le hk le,Nat.lt_of_lt_of_le ht le,
    fun i => ⟨(hw i).1,Nat.lt_of_lt_of_le (hw i).2 le⟩⟩

def scaleBudget {A : Type} (t : Logic.Test m A) :=
  10^12 * (Logic.N t + 1)^5 * (Logic.K t + 1)

theorem register_budget {g : Nat} {F : Digits.CNF m g} (s : Digits.Short F)
    (i j : Fin m) :
    let t := Digits.test F i j
    Logic.K t < 2^(2*(Logic.N t - 1)) ∧ scaleBudget t ≤ 2^(40 + 7*Logic.N t) := by
  intro t
  have aux : t.as.length = 2*g + 2*F.length := Digits.aux_length _ _
  have eq : 2*(Logic.N t - 1) = 4*(m + (m+g) + F.length) := by
    unfold Logic.N
    omega
  have k : Logic.K t < 2^(2*(Logic.N t - 1)) := by
    rw [eq]
    exact Digits.K_bits s
  have half : Logic.K t + 1 ≤ 2^(2*Logic.N t) :=
    Nat.le_trans k (Nat.pow_le_pow_right (by decide) (by omega))
  have count : Logic.N t + 1 ≤ 2^(Logic.N t) := Nat.lt_two_pow_self
  refine ⟨k,?_⟩
  unfold scaleBudget
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (show 10^12 ≤ 2^40 by decide) (Nat.pow_le_pow_left count 5)) half)
  rw [←Nat.pow_mul, ←Nat.pow_add, ←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem target_lower {A : Type} (xs : Digits.Column.Table A)
    (h : ∀ x ∈ xs, 0 < x.digit) :
    2^(2*xs.length) ≤ 3 * Digits.Column.numeral Digits.Column.digit xs + 1 := by
  induction xs with
  | nil => simp [Digits.Column.numeral]
  | cons x xs ih =>
    have pos := h x (List.mem_cons_self)
    have prev := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.pow_add,Digits.Column.numeral]
    omega

theorem register_width {g : Nat} (F : Digits.CNF m g) (i j : Fin m) :
    let t := Digits.test F i j
    2^(Logic.N t - 1) ≤ 3*t.T + 1 := by
  intro t
  have aux : t.as.length = 2*g + 2*F.length := Digits.aux_length _ _
  have eq : Logic.N t - 1 = 2*(Digits.table F).length := by
    unfold Logic.N
    rw [Digits.column_count]
    omega
  rw [eq]
  apply target_lower (Digits.table F)
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact Nat.zero_lt_one
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact Nat.zero_lt_succ _

theorem precision (p : Expr m) (i j : Fin m) (d : Nat) :
    let t := p.test i j
    2^d * (scaleBudget t)^2 ≤ 2^(d+80+14*Logic.N t) := by
  intro t
  have budget : scaleBudget t ≤ 2^(40+7*Logic.N t) := (register_budget p.short i j).2
  apply Nat.le_trans (Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_left budget 2))
  rw [←Nat.pow_mul, ←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem precision_polynomial (M : Machine) (c k d : Nat) :
    ∃ a b, ∀ w : Complexity.Word,
      let n := Bridge.Sim.size M (width c k w)
      let p := circuit (initFormula M c k w) (formula M c k w) n
      let t := p.test (tagS n) (tagT n)
      let e := d + 80 + 14*Logic.N t
      e ≤ powerBound a b w.length ∧ 2^d * (scaleBudget t)^2 ≤ 2^e := by
  obtain ⟨u,v,h⟩ := test_polynomial M c k
  obtain ⟨a,b,bound⟩ := (PolynomialBound.constant (d+80)).add
    ((PolynomialBound.constant 14).mul (PolynomialBound.power u v))
  refine ⟨a,b,?_⟩
  intro w n p t e
  exact ⟨Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 14 (h w).2.1) (d+80)) (bound w.length), precision p _ _ d⟩

end Bloom.MachineGraph
