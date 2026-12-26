import Bloom.CertSweep

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref
open V Sweep

def directed :=
  faces.flatMap fun f => (cycle f).zip ((cycle f).tail ++ (cycle f).take 1)

def validFace (f : Face) : Bool :=
  decide ((cycle f).Nodup ∧ 3 ≤ (cycle f).length) &&
  ((cycle f).all fun i => i < 24) &&
  if f = .H then decide (path f = [])
  else decide (path f = f :: path (parent f) ∧ (path f).Nodup ∧
    ((List.range 24).filter (fixes f)).length = 2) && fixes f (anchor f)

theorem incidence :
    directed.length = 72 ∧ directed.Nodup ∧
    (directed.all fun e => (e.2,e.1) ∈ directed) = true ∧
    ((List.range 24).all fun i => (faces.filter fun f => i ∈ cycle f).length = 3) = true ∧
    faces.all validFace = true := by decide +kernel

def family : List Face := [.A,.E,.G]

def offset : Face → Plane
  | .E => ⟨scale (1/10000000) r.N,0⟩
  | .G => s
  | _ => ⟨⟨0,0,0⟩,0⟩

def strictRows (f : Face) : List Nat :=
  (List.range 24).filter fun i =>
    decide (i ∉ cycle f ∧ ¬(f ∈ [.H,.C] ∧ i ∈ [2,5,16,17]))

def slack (f : Face) (i : Nat) : X :=
  let p := node i
  match family.find? (fun g => i ∈ cycle g) with
  | some g =>
    if f ∈ family then
      (offset f).B - (offset g).B - dot ((offset f).N - (offset g).N) p
    else (plane f).B - dot (plane f).N p
  | none => (plane f).B - dot (plane f).N p

def orientation (f : Face) : X :=
  let l := if f = .Z then [14,5,15] else cycle f
  let p := node (l[0]?.getD 0)
  let q := node (l[1]?.getD 0)
  let r := node (l[2]?.getD 0)
  dot (plane f).N (cross (q-p) (r-p))

def divisor (f : Face) : X := 1 + dot (unit (plane f).N) (unit (plane (parent f)).N)

def strictCheck (f : Face) :=
  (decide (f = .P) || Expr.positive bounds (orientation f)) &&
    Expr.positive bounds (divisor f) &&
    (strictRows f).all (fun i => Expr.positive bounds (slack f i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem support_ok : faces.all strictCheck = true := by decide +kernel

theorem support (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    (f : Face) (mem : f ∈ faces) :
    (f ≠ .P → 0 < Expr.eval sqrt vals (orientation f)) ∧
    0 < Expr.eval sqrt vals (divisor f) ∧
    ∀ i ∈ strictRows f, 0 < Expr.eval sqrt vals (slack f i) := by
  have h := List.all_eq_true.mp support_ok f mem
  simp only [strictCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨fun ne => Expr.pos sqrt params (h.1.1.resolve_left ne),Expr.pos sqrt params h.1.2,
    fun i hi => Expr.pos sqrt params (h.2 i hi)⟩

end Ref
end Bloom.Cert
