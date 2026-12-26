import Bloom.CertHull
import Bloom.CertReference

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Developed
open V

def L := unit ⟨15,0,2⟩
def J : Pt := ⟨1,0,47/100⟩

def gap (p : Pt) := dot J (p - node 2)

def ell (f : Face) : X :=
  let N := unit (plane f).N
  (-(N.y)) / dot N L

def m (f : Face) : X := (norm ⟨15,0,2⟩ * ell f - 30)/2

def increment (f : Face) : Pt :=
  let U : Pt := ⟨2,1,m f⟩
  scale (dot F U) F - scale (norm ⟨1,ell f,0⟩) L

def moved (f : Face) (i : Nat) := place (fun _ => some 1) f i

def stripTest (f : Face) : Bool :=
  Expr.positive bounds (ell f) &&
  Expr.positive bounds (-(dot J (increment f))-19/100) &&
  Expr.positive bounds (m f*J.z-norm ⟨2,1,0⟩-1/10) &&
  ((cycle f).all fun i => decide (i = 17 ∨ (f = .P ∧ i = 2)) ||
    Expr.positive bounds (-(gap (moved f i))))

def ctrl (i : Nat) := node i + cross (w .A) (node i - node (anchor .A))

def test (i : Nat) := decide (i ∈ [2,17]) ||
  (Expr.positive bounds (gap (node i)) && Expr.positive bounds (gap (ctrl i)) &&
  Expr.positive bounds (gap (moved .A i)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gaps : [.P,.C].all stripTest = true ∧ (cycle .A).all test = true := by decide +kernel

variable {vals : Param → K}

theorem strips (sqrt : Root K) (params : Brackets bounds vals) (f : Face) (hf : f ∈ [.P,.C]) :
    0 < Expr.eval sqrt vals (ell f) ∧
    Expr.eval sqrt vals (dot J (increment f)) < -(19/100) ∧
    1/10 < Expr.eval sqrt vals (m f*J.z-norm ⟨2,1,0⟩) ∧
    ∀ i ∈ cycle f, i ≠ 17 → (f = .P → i ≠ 2) →
      dot (Expr.point sqrt vals J) (Expr.point sqrt vals (moved f i)) <
        dot (Expr.point sqrt vals J) (Expr.point sqrt vals (node 2)) := by
  have h := List.all_eq_true.mp gaps.1 f hf
  simp only [stripTest,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  refine ⟨Expr.pos sqrt params h.1.1.1,?_,?_,?_⟩
  · have hh : 0 < -Expr.eval sqrt vals (dot J (increment f)) -
        (↑(19:Int) : K)/(↑(100:Int) : K) := Expr.pos sqrt params h.1.1.2
    rw [Ring.intCast_ofNat 19,Ring.intCast_ofNat 100] at hh
    grind
  · have hh : 0 < Expr.eval sqrt vals (m f*J.z-norm ⟨2,1,0⟩) -
        (↑(1:Int) : K)/(↑(10:Int) : K) := Expr.pos sqrt params h.1.2
    rw [Ring.intCast_one,Ring.intCast_ofNat 10] at hh
    exact OrderedAdd.sub_pos_iff.mp hh
  · intro i hi ni nf
    have hh : 0 < -dot (Expr.point sqrt vals J)
        (Expr.point sqrt vals (moved f i) - Expr.point sqrt vals (node 2)) :=
      Expr.pos sqrt params ((h.2 i hi).resolve_left (by grind))
    rw [Sweep.Leaf.linear] at hh
    grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem fullA (sqrt : Root K) (vals : Param → K) (i : Nat) :
    Expr.point sqrt vals (moved .A i) =
      Arc.turn (Sweep.origin sqrt vals .A) (Sweep.vector sqrt vals .A)
        (Expr.point sqrt vals (node i)) 1 := by
  let v := Expr.point sqrt vals (node i)
  let o := Sweep.origin sqrt vals .A
  let a := scale (↑(1:Int) : K) (Sweep.vector sqrt vals .A)
  let d := v-o
  change o + (d + scale ((↑(2:Int) : K)/((↑(1:Int) : K)+dot a a))
    (cross a (d + cross a d))) = _
  dsimp only [a]
  rw [Ring.intCast_ofNat 2,Ring.intCast_one]
  have eq (u : V K) : o + (d+u) = v+u := by
    simp only [d, add_eq, sub_eq, V.mk.injEq]
    grind
  exact eq _

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem tangentA (sqrt : Root K) (vals : Param → K) (i : Nat) :
    Expr.point sqrt vals (ctrl i) =
      Arc.control (Sweep.origin sqrt vals .A) (Sweep.vector sqrt vals .A)
        (Expr.point sqrt vals (node i)) 0 1 := by
  unfold Arc.control
  rw [Sweep.zero_turn]
  have eq : (1-0)/Arc.den (Sweep.vector sqrt vals .A) 0 1 = (1:K) := by
    unfold Arc.den
    rw [Field.div_eq_mul_inv]
    simp only [Semiring.zero_mul,Semiring.add_zero,Field.inv_one]
    grind
  dsimp only
  rw [eq]
  have he (u : V K) : scale (1:K) u = u := by
    cases u
    simp only [scale, Semiring.one_mul]
  rw [he]
  rfl

theorem movingA (sqrt : Root K) (params : Brackets bounds vals)
    {i : Nat} (hi : i ∈ cycle .A) (ni : i ∉ [2,17]) {z : K} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    dot (Expr.point sqrt vals J) (Expr.point sqrt vals (node 2)) <
      dot (Expr.point sqrt vals J)
        (Arc.turn (Sweep.origin sqrt vals .A) (Sweep.vector sqrt vals .A)
          (Expr.point sqrt vals (node i)) z) := by
  have h := List.all_eq_true.mp gaps.2 i hi
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ni,false_or] at h
  let o := Sweep.origin sqrt vals .A
  let w := Sweep.vector sqrt vals .A
  let v := Expr.point sqrt vals (node i)
  obtain ⟨a,b,c,ha,hb,hc,_,tot,eq⟩ := Arc.triangle o w v
    (show (0:K) ≤ 0 from le_refl _) (show (0:K) < 1 from by grind) hz hz'
  rw [eq,Sweep.zero_turn]
  dsimp only [o,w,v]
  rw [← tangentA, ← fullA]
  have high (p : Pt) (hp : Expr.positive bounds (gap p)) :
      dot (Expr.point sqrt vals J) (Expr.point sqrt vals (node 2)) <
        dot (Expr.point sqrt vals J) (Expr.point sqrt vals p) := by
    rw [← OrderedAdd.sub_pos_iff,← Sweep.Leaf.linear]
    exact Expr.pos sqrt params hp
  let P := fun x : V K => dot (Expr.point sqrt vals J) (Expr.point sqrt vals (node 2)) <
        dot (Expr.point sqrt vals J) x
  apply Hull.lower (P := P) _ (fun _ h => h)
  exact .mix ha hb hc tot (.point (high _ h.1.1)) (.point (high _ h.1.2)) (.point (high _ h.2))

end Ref.Developed
end Bloom.Cert
