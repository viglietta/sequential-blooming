import Bloom.CertExact
import Bloom.CertSupport

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref
open V

def triple : Nat → Face × Face × Face
  | 0 => (.H,.B,.a)
  | 1 => (.E,.B,.a)
  | 2 => (.H,.P,.A)
  | 3 => (.G,.a,.C)
  | 4 => (.H,.a,.c)
  | 5 => (.H,.P,.Z)
  | 6 => (.C,.c,.T)
  | 7 => (.H,.A,.b)
  | 8 => (.A,.b,.B)
  | 9 => (.H,.B,.D)
  | 10 => (.B,.b,.D)
  | 11 => (.H,.b,.d)
  | 12 => (.H,.D,.d)
  | 13 => (.b,.D,.d)
  | 14 => (.H,.c,.Z)
  | 15 => (.C,.c,.Z)
  | 16 => (.C,.P,.Z)
  | 17 => (.C,.P,.A)
  | 18 => (.A,.E,.B)
  | 19 => (.A,.E,.G)
  | 20 => (.A,.G,.C)
  | 21 => (.E,.G,.a)
  | 22 => (.c,.a,.T)
  | _ => (.C,.a,.T)

theorem incident_table (f : Face) :
    ∀ i ∈ cycle f, i < 24 ∧
      (f = (triple i).1 ∨ f = (triple i).2.1 ∨ f = (triple i).2.2) := by
  cases f <;> decide +kernel

variable (sqrt : Root K) (vals : Param → K)

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem divE (a b : X) : Expr.eval sqrt vals (a/b) = Expr.eval sqrt vals a / Expr.eval sqrt vals b := rfl
omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem addE (a b : X) : Expr.eval sqrt vals (a+b) = Expr.eval sqrt vals a + Expr.eval sqrt vals b := rfl

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem base_iff (i j k t : Nat) :
    let p := fun i => Expr.point sqrt vals (old i)
    On sqrt vals (base i j k) (old t) ↔
      dot (cross (p j-p i) (p k-p i)) (p t) = dot (cross (p j-p i) (p k-p i)) (p i) := Iff.rfl

def At3 (i : Nat) :=
  let fs := triple i
  On sqrt vals (plane fs.1) (node i) ∧ On sqrt vals (plane fs.2.1) (node i) ∧
    On sqrt vals (plane fs.2.2) (node i)

set_option maxHeartbeats 1000000 in
private theorem original :
    At3 sqrt vals 0 ∧ At3 sqrt vals 1 ∧ At3 sqrt vals 3 ∧ At3 sqrt vals 4 ∧
    At3 sqrt vals 7 ∧ At3 sqrt vals 8 ∧ At3 sqrt vals 9 ∧ At3 sqrt vals 10 ∧
    At3 sqrt vals 11 ∧ At3 sqrt vals 12 ∧ At3 sqrt vals 13 := by
  have hA := on_base sqrt vals 7 8 1
  have hH := on_base sqrt vals 9 12 11
  have hB := on_base sqrt vals 0 1 8
  have ha := on_base sqrt vals 1 0 4
  have hb := on_base sqrt vals 8 7 11
  have hd := on_base sqrt vals 13 11 12
  have hD := on_base sqrt vals 10 13 12
  have hC := on_base sqrt vals 3 6 5
  have hc := on_base sqrt vals 6 4 5
  refine ⟨⟨?_,hB.1,ha.2.1⟩,⟨normalize sqrt hA.2.2,hB.2.1,ha.1⟩,
    ⟨normalize sqrt ?_,?_,normalize sqrt hC.1⟩,⟨?_,ha.2.2,hc.2.1⟩,
    ⟨?_,normalize sqrt hA.1,hb.2.1⟩,⟨normalize sqrt hA.2.1,hb.1,hB.2.2⟩,
    ⟨hH.1,?_,?_⟩,⟨?_,?_,hD.1⟩,⟨hH.2.2,hb.2.2,hd.2.1⟩,
    ⟨hH.2.1,hD.2.2,hd.2.2⟩,⟨?_,hD.2.1,hd.1⟩⟩
  all_goals
    simp only [triple,plane,node,a,H,B,base_iff]
    simp only [dot,cross,sub_eq,Expr.point,old,
      divE,addE,Expr.eval,Semiring.natCast_eq_ofNat]
    grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exact_at {t₀ : Param → K} (params : Brackets bounds t₀)
    (i : Nat) (hi : i < 24) : At3 sqrt t₀ i := by
  have cases24 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  obtain ⟨p0,p1,p3,p4,p7,p8,p9,p10,p11,p12,p13⟩ := original sqrt t₀
  rcases cases24 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0
  · exact p1
  · exact solved sqrt params H P A (by decide +kernel)
  · exact p3
  · exact p4
  · exact solved sqrt params H P Z (by decide +kernel)
  · exact solved sqrt params C c T (by decide +kernel)
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact solved sqrt params H c Z (by decide +kernel)
  · exact solved sqrt params C c Z (by decide +kernel)
  · exact solved sqrt params C P Z (by decide +kernel)
  · exact solved sqrt params C P A (by decide +kernel)
  · obtain ⟨e,_,b⟩ := solved sqrt params A r B (by decide +kernel)
    exact ⟨e,e,b⟩
  · have e := (solved sqrt params A s r (by decide +kernel)).1
    exact ⟨e,e,e⟩
  · obtain ⟨e,_,b⟩ := solved sqrt params A s C (by decide +kernel)
    exact ⟨e,e,b⟩
  · obtain ⟨e,_,b⟩ := solved sqrt params A t a (by decide +kernel)
    exact ⟨e,e,b⟩
  · exact solved sqrt params c a T (by decide +kernel)
  · exact solved sqrt params C a T (by decide +kernel)

theorem planar {t₀ : Param → K} (params : Brackets bounds t₀)
    {f : Face} {i : Nat} (hi : i ∈ cycle f) : On sqrt t₀ (plane f) (node i) := by
  obtain ⟨lt,mem⟩ := incident_table f i hi
  obtain ⟨l,m,r⟩ := exact_at sqrt params i lt
  rcases mem with rfl | rfl | rfl
  · exact l
  · exact m
  · exact r

end Ref
end Bloom.Cert
