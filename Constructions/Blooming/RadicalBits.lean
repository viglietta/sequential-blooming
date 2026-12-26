import Blooming.RadicalBitsDirect

namespace Bloom.Search.RealSpace.Radical.Bits

def flag (o t : Ordering) : Code := .lit (if o = t then 1 else 0)

def probe (c : Code) (t : Ordering) : Code :=
  .choose c (flag .lt t) (flag .eq t) (flag .gt t)

def test (c : Code) (t : Ordering) : Cursor := .test .pos .neg (probe c t)

def order (q : ℚ) := if q < 0 then Ordering.lt else if q = 0 then .eq else .gt

theorem flag_uses (s : List ℚ) (o t : Ordering) : (flag o t).Uses s := by
  change Allowed s (if o = t then 1 else 0)
  split
  · exact one_ok _
  · exact zero_ok _

theorem question (c : Code) (t : Ordering) :
    (test c t).expr.val.testBit 0 = decide (order c.run = t) := by
  have q := (encode_ok (probe c t)).positive
  change (test c t).expr.val.testBit 0 = _ at q
  rw [q,probe,Code.run]
  unfold order branch
  split
  · cases t <;> simp [flag,Code.run]
  split <;> cases t <;> simp [flag,Code.run]

def calls (D : Nat) := 2*D+3

def update (u D : Nat) (c : Code) (t : Ordering) :=
  Wire.advance u (calls D) (test c t).oracle

def initial (u D : Nat) := Wire.start u (calls D)

def storage (u D : Nat) := Wire.budget u (calls D)

theorem storage_formula (u D : Nat) :
    storage u D = (2*D+4) * (4*(u+(2*D+3)+2)+6)+1 := rfl

theorem code_trace {s : List ℚ} {c : Code} {u D : Nat} (w : 0 < u) (f : FitsList u s)
    (h : c.Uses s) (e : c.depth ≤ D) (t : Ordering) :
    Bridge.Cycle.Trace (update u D c t) (storage u D) (initial u D)
      (decide (order c.run = t)) := by
  have ok : (probe c t).Uses s := ⟨h,flag_uses ..,flag_uses ..,flag_uses ..⟩
  have b : (probe c t).depth ≤ D+1 := by
    simp [probe,Code.depth,flag,e]
  have l : Low u (calls D) (test c t).expr :=
    ((low_encode w f ok).positive w).up (by unfold calls;omega)
  rw [update,Cursor.oracle_ok,← question]
  exact Wire.initial l w

end Bloom.Search.RealSpace.Radical.Bits

namespace Bloom.Search.RealSpace.K
open Radical
open Radical.Bits

def depthCap (x : K) := x.nodes * (x.nodes*x.nodes + 5*x.nodes + 2)

theorem bit_space {u : Nat} (x : K) (w : 0 < u) (f : FitsList u x.inputs) (t : Ordering) :
    Bridge.Cycle.Trace (Bits.update u x.depthCap x.gate.code t) (storage u x.depthCap)
      (initial u x.depthCap) (decide (x.sign = t)) := by
  have e : order x.gate.code.run = x.sign := by rw [x.gate.correct];rfl
  rw [← e]
  exact code_trace w f x.gate_uses x.polynomial_depth t

theorem bit_answer {u : Nat} (x : K) (w : 0 < u) (f : FitsList u x.inputs) (t : Ordering) :
    ∃ b : Bool, Bridge.Cycle.Trace (Bits.update u x.depthCap x.gate.code t) (storage u x.depthCap)
      (initial u x.depthCap) b ∧ (b = true ↔
        match t with
        | .lt => x.val < 0
        | .eq => x.val = 0
        | .gt => 0 < x.val) := by
  refine ⟨_,x.bit_space w f t,?_⟩
  rw [decide_eq_true_eq]
  cases t
  · exact x.sign_spec.1
  · exact x.sign_spec.2.1
  · exact x.sign_spec.2.2

end Bloom.Search.RealSpace.K
