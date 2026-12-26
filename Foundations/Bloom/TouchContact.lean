import Bloom.TouchTests

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Touch
open Sweep V

variable (sqrt : Root K) {vals : Param → K}

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem contactHull {p : V K} {t : Prop} {q : Nat → V K} {xs : List Nat}
    (h : Hull (fun y => ∃ i, (t ∧ i ∈ xs) ∧ q i = y) p) :
    t ∧ Hull (fun y => ∃ i ∈ xs, q i = y) p := by
  induction h with
  | point hh =>
    obtain ⟨i,⟨ht,hi⟩,rfl⟩ := hh
    exact ⟨ht,.point ⟨i,hi,rfl⟩⟩
  | mix ha hb hc sum _ _ _ ih1 ih2 ih3 =>
    exact ⟨ih1.1,.mix ha hb hc sum ih1.2 ih2.2 ih3.2⟩

namespace Chart

def tip (vals : Param → K) (a : Chart) (z : K) (i : Nat) : V K :=
  if a.back then Expr.point sqrt vals (fixedPt a.k i).point
  else position sqrt vals a.k.hinge (bodyPt a.k i) z

def touching (vals : Param → K) (a : Chart) (z : K) :=
  Hull fun y => ∃ i, a.Pattern sqrt vals z i ∧ a.tip sqrt vals z i = y

def ridge (vals : Param → K) (a : Chart) (z : K) (xs : List Nat) :=
  Hull fun y => ∃ i ∈ xs, a.tip sqrt vals z i = y

theorem end_time (params : Brackets bounds vals) {a : Chart} (ok : a.check = true) (h : a.early = []) {p : V K} {z : K}
    (hp : a.touching sqrt vals z p) :
    z = Expr.eval sqrt vals a.t ∧ a.ridge sqrt vals z a.late p := by
  have step : 0 < Expr.eval sqrt vals a.t - Expr.eval sqrt vals a.s := by
    exact Expr.pos sqrt params (Bool.and_eq_true _ _ |>.mp ok).1
  apply contactHull
  apply Hull.nest hp
  rintro _ ⟨i,⟨l,r⟩,rfl⟩
  have time := l.resolve_right (by simp [h])
  exact .point ⟨i,⟨time,r.resolve_left (by grind)⟩,rfl⟩

theorem start_time (params : Brackets bounds vals) {a : Chart} (ok : a.check = true) (h : a.late = []) {p : V K} {z : K}
    (hp : a.touching sqrt vals z p) :
    z = Expr.eval sqrt vals a.s ∧ a.ridge sqrt vals z a.early p := by
  have step : 0 < Expr.eval sqrt vals a.t - Expr.eval sqrt vals a.s := by
    exact Expr.pos sqrt params (Bool.and_eq_true _ _ |>.mp ok).1
  apply contactHull
  apply Hull.nest hp
  rintro _ ⟨i,⟨l,r⟩,rfl⟩
  have time := r.resolve_right (by simp [h])
  exact .point ⟨i,⟨time,l.resolve_left (by grind)⟩,rfl⟩

theorem backward (params : Brackets bounds vals)
    {a : Chart} (back : a.back = true)
    {f : V K → K} (hf : Affine f)
    (hs : ∀ x, Expr.eval sqrt vals (a.score x) = f (Expr.point sqrt vals x))
    (ok : a.check = true) (flat : a.Flat sqrt vals)
    (onPlane : ∀ i ∈ cycle a.k.moving, f (Expr.point sqrt vals (bodyPt a.k i).point) = 0)
    {z : K} (hz : a.Range sqrt vals z) {p : V K}
    (hp : a.k.facePair.body sqrt vals z p) (hq : a.k.facePair.obstacle sqrt vals p) :
    a.touching sqrt vals z p := by
  let score := fun x => f (motion sqrt vals a.k.hinge true z x)
  have affine : Affine score := affine_turn hf _ _ _
  have zero : score p = 0 := by
    apply hull_eq affine hp
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    change f (motion sqrt vals a.k.hinge true z (motion sqrt vals a.k.hinge false z
      (Expr.point sqrt vals (bodyPt a.k i).point))) = 0
    rw [undo,onPlane i hi]
  refine (expose (Q:=fun y => ∃ i, a.Pattern sqrt vals z i ∧ a.tip sqrt vals z i = y)
    affine hq ?_).2 zero
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  have mem : i ∈ a.labels := by rw [labels,back]; exact hi
  have bound := upper sqrt params hf hs ok flat hz mem
  simp only [sample,back,↓reduceIte] at bound
  exact ⟨bound.1,fun e => .point ⟨i,bound.2 e,by rw [tip,back]; rfl⟩⟩

theorem forward (params : Brackets bounds vals)
    {a : Chart} (back : a.back = false)
    {f : V K → K} (hf : Affine f)
    (hs : ∀ x, Expr.eval sqrt vals (a.score x) = f (Expr.point sqrt vals x))
    (ok : a.check = true) (flat : a.Flat sqrt vals)
    (onPlane : ∀ i ∈ cycle a.k.fixed, 0 ≤ f (Expr.point sqrt vals (fixedPt a.k i).point))
    {z : K} (hz : a.Range sqrt vals z) {p : V K}
    (hp : a.k.facePair.body sqrt vals z p) (hq : a.k.facePair.obstacle sqrt vals p) :
    a.touching sqrt vals z p := by
  have nonneg : 0 ≤ f p := by
    have hh : -f p ≤ 0 := by
      refine (expose (Q:=fun _ => True) (affine_neg hf) hq ?_).1
      rintro _ ⟨c,hc,rfl⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      refine ⟨?_,fun _ => .point trivial⟩
      change -f (Expr.point sqrt vals (fixedPt a.k i).point) ≤ 0
      have := onPlane i hi
      grind
    grind
  suffices hh : f p ≤ 0 ∧ (f p = 0 → a.touching sqrt vals z p) from hh.2 (by grind)
  apply expose hf hp
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  have mem : i ∈ a.labels := by rw [labels,back]; exact hi
  have bound := upper sqrt params hf hs ok flat hz mem
  simp only [sample,back,Bool.false_eq_true,↓reduceIte] at bound
  exact ⟨bound.1,fun e => .point ⟨i,bound.2 e,by rw [tip,back]; rfl⟩⟩

end Chart

end Ref.Touch
end Bloom.Cert
