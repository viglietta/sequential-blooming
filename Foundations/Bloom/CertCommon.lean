import Bloom.CertRetain

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep.Leaf
open V

variable (sqrt : Root K) {vals : Param → K}

def paired (f : Face) (i : Nat) :=
  i ∈ cycle f ∨ (f = .A ∧ (i ∈ cycle .E ∨ i ∈ cycle .G))

instance (f : Face) (i : Nat) : Decidable (paired f i) := by unfold paired; infer_instance

theorem paired_on (params : Brackets bounds vals) {f : Face} {i : Nat} (h : paired f i) :
    On sqrt vals (plane f) (node i) := by
  rcases h with h | ⟨rfl,h|h⟩
  · exact planar sqrt params h
  · exact planar sqrt params (f := .E) h
  · exact planar sqrt params (f := .G) h

theorem on_pair (params : Brackets bounds vals) {f : Face} {i j : Nat}
    (h : paired f i) (e : paired f j) :
    let p := Expr.point sqrt vals
    dot (p (plane f).N) (p (node i) - p (node j)) = 0 := by
  have h1 := paired_on sqrt params h
  have h2 := paired_on sqrt params e
  unfold On at h1 h2
  dsimp only
  rw [linear,h1,h2]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem collinear (n m x y : V K)
    (hx : dot n x = 0) (hy : dot n y = 0) (kx : dot m x = 0) (ky : dot m y = 0)
    (nonzero : dot (cross n m) (cross n m) ≠ 0) : cross x y = ⟨0,0,0⟩ := by
  let d := cross n m
  have e (v : V K) : cross d v = scale (dot n v) m - scale (dot m v) n := by
    simp only [d,cross,scale,dot,sub_eq,V.mk.injEq]
    grind
  have e1 : cross d x = ⟨0,0,0⟩ := by rw [e,hx,kx]; simp only [scale,sub_eq,V.mk.injEq]; grind
  have e2 : cross d y = ⟨0,0,0⟩ := by rw [e,hy,ky]; simp only [scale,sub_eq,V.mk.injEq]; grind
  have e3 : dot d d ≠ 0 := nonzero
  clear_value d
  clear e nonzero hx kx hy ky
  simp only [cross,dot,V.mk.injEq] at *
  have inv := Field.mul_inv_cancel e3
  grind

def strength (g : Face) :=
  let n := cross A.N (plane g).N
  dot n n

theorem along (params : Brackets bounds vals) {i j k : Nat} (g : Face)
    (h : paired .A i ∧ paired .A j ∧ paired .A k ∧ paired g i ∧ paired g j ∧ paired g k)
    (ok : Expr.positive bounds (strength g)) :
    let p := Expr.point sqrt vals
    cross (p (node i)-p (node j)) (p (node k)-p (node i)) = ⟨0,0,0⟩ := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have nz : Expr.eval sqrt vals (strength g) ≠ 0 := by
    have := Expr.pos sqrt params ok
    grind
  exact collinear _ _ _ _ (on_pair sqrt params a b) (on_pair sqrt params c a)
    (on_pair sqrt params d e) (on_pair sqrt params f d) nz

theorem aligned (params : Brackets bounds vals) {l : Leaf} {i j n : Nat}
    (e : l.common = [i,j]) (hn : l.exempt (some n)) :
    let p := Expr.point sqrt vals
    cross (p (node i)-p (node j)) (p (node n)-p (node i)) = ⟨0,0,0⟩ := by
  have h : n ∈ l.common ∨ l.extra = some n := _root_.of_decide_eq_true hn
  rw [e] at h
  rcases h with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp only [cross,sub_eq,V.mk.injEq] <;> grind
  · unfold extra at h
    rw [e] at h
    split at h <;> simp only [Option.some.injEq,reduceCtorEq] at h
    · rename_i _ ids
      simp only [List.cons.injEq,and_true] at ids
      rcases ids with ⟨rfl,rfl⟩
      subst n
      exact along sqrt params .a (by decide +kernel) (by decide +kernel)
    · rename_i _ ids
      simp only [List.cons.injEq,and_true] at ids
      rcases ids with ⟨rfl,rfl⟩
      subst n
      exact along sqrt params .B (by decide +kernel) (by decide +kernel)
    · rename_i _ ids
      simp only [List.cons.injEq,and_true] at ids
      rcases ids with ⟨rfl,rfl⟩
      subst n
      exact along sqrt params .C (by decide +kernel) (by decide +kernel)
    · rename_i _ ids
      simp only [List.cons.injEq,and_true] at ids
      rcases ids with ⟨rfl,rfl⟩
      subst n
      exact along sqrt params .C (by decide +kernel) (by decide +kernel)

theorem exempt_value (params : Brackets bounds vals) {l : Leaf}
    (len : l.common.length ≤ 2) (u : Corner) (hu : TrueTag sqrt vals u)
    (eu : l.exempt u.tag) : l.projection sqrt vals u =
      dot (l.axis sqrt vals) (Expr.point sqrt vals (node (l.common.headD 0))) := by
  cases h : u.tag with
  | none => rw [h] at eu; contradiction
  | some n =>
    rw [h] at eu
    unfold projection
    rw [hu n h]
    generalize e : l.common = cs at len ⊢
    match cs with
    | [] => simp [exempt,extra,e] at eu
    | [i] =>
      have hn : n = i := by simpa [exempt,extra,e] using eu
      rw [hn]
      rfl
    | [i,j] =>
      have h0 := aligned sqrt params e eu
      let p := Expr.point sqrt vals
      let q := actual (K := K) l.q
      let d := p (node i) - p (node j)
      have e0 := scalar_triple q d (p (node n)) (p (node i))
      have zd : cross d (p (node n)-p (node i)) = ⟨0,0,0⟩ := h0
      rw [zd] at e0
      have ze : dot q ⟨0,0,0⟩ = 0 := by simp only [dot]; grind
      rw [ze] at e0
      unfold axis
      rw [e]
      change dot (cross q d) (p (node n)) = dot (cross q d) (p (node i))
      grind
    | i::j::k::cs => simp at len

theorem comparison (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    {u r : Corner} (hu : u ∈ l.moving) (hr : r ∈ l.fixed) :
    l.projection sqrt vals r ≤ l.projection sqrt vals u := by
  have h := signs sqrt params mem
  by_cases hs : l.exempt u.tag = true ∧ l.exempt r.tag = true
  · have len : l.common.length ≤ 2 := by
      have m := h.1
      unfold metadata at m
      generalize l.common = cs at m ⊢
      match cs with
      | [] | [_] | [_,_] => simp
      | _::_::_::_ => simp at m
    rw [exempt_value sqrt params len u (retained sqrt params hu) hs.1,
      exempt_value sqrt params len r (frame sqrt params _ _ _ hr) hs.2]
    exact le_refl _
  · exact le_of_lt (h.2.2 u hu r hr hs)

end Ref.Sweep.Leaf
end Bloom.Cert
