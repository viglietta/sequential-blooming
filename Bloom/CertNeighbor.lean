import Bloom.CertDirect

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep.Collapsed.Rule
open V

variable (sqrt : Root K) {vals : Param → K}

private theorem permitted (params : Brackets bounds vals) {r : Rule} (nr : r.extra = false)
    {i : Nat} (h : r.permit i) :
    r.height sqrt vals (Expr.point sqrt vals (node i)) = r.level sqrt vals := by
  let p := Expr.point sqrt vals
  have aux (j : Nat) (h : r.second = some j)
      (hz : cross (p (node r.base)-p (node j)) (p (node i)-p (node r.base)) = ⟨0,0,0⟩) :
      r.height sqrt vals (p (node i)) = r.level sqrt vals := by
    have he := Leaf.scalar_triple (actual r.q) (p (node r.base)-p (node j))
      (p (node i)) (p (node r.base))
    rw [hz] at he
    have zero (q : V K) : dot q ⟨0,0,0⟩ = 0 := by simp only [dot]; grind
    rw [zero] at he
    unfold level height vectorQ
    rw [h]
    have hz' : ∀ a b : K, 0 = a-b → a = b := by intros; grind
    exact hz' _ _ he
  simp only [permit,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|⟨a,b,rfl⟩)|⟨a,b,rfl⟩
  · exact accepted sqrt params (.inl nr) (by simp [accept,h])
  · apply aux 18 b
    rw [a]
    exact Leaf.along sqrt params .B (by decide +kernel) (by decide +kernel)
  · apply aux 21 b
    rw [a]
    exact Leaf.along sqrt params .a (by decide +kernel) (by decide +kernel)

def Exposed (sqrt : Root K) (vals : Param → K) (r : Rule) (ls : List Corner) (q : V K) :=
  ls.all r.ordinary = true → r.seam sqrt vals q

private theorem on_line (params : Brackets bounds vals) {r : Rule} (nr : r.extra = false)
    {ls : List Corner} {p : Corner} (hp : p ∈ ls) (tag : TrueTag sqrt vals p)
    (h : p.tag.any r.permit = true) :
    r.height sqrt vals (Expr.point sqrt vals p.point) = r.level sqrt vals ∧
    r.Exposed sqrt vals ls (Expr.point sqrt vals p.point) := by
  cases e : p.tag with
  | none => simp [e] at h
  | some i =>
    have hi : r.permit i := by simpa [e] using h
    rw [tag _ e]
    refine ⟨permitted sqrt params nr hi,?_⟩
    intro all
    have ok : r.allowed i := by
      have he := List.all_eq_true.mp all p hp
      simpa [ordinary,e,hi] using he
    exact .point ⟨i,ok,rfl⟩

theorem neighbor_contact (params : Brackets bounds vals) {r : Rule} (mem : r ∈ neighbors)
    {z : K} (lo : Expr.eval sqrt vals (r.leaf.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals r.leaf.finish)
    {q : V K} (hp : r.leaf.body sqrt vals z q) (hq : r.leaf.obstacle sqrt vals q) :
    r.seam sqrt vals q := by
  have ok := List.all_eq_true.mp neighbors_ok.2.2 r mem
  simp only [neighbor,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨nr,t⟩,m⟩,f⟩,g⟩ := ok
  have lt : Expr.eval sqrt vals (r.leaf.start.getD 0) < Expr.eval sqrt vals r.leaf.finish :=
    OrderedAdd.sub_pos_iff.mp (Expr.pos sqrt params t)
  have h := expansion sqrt params lt lo hi hp
  let n := r.vectorQ sqrt vals
  let b := r.level sqrt vals
  have lower : ∀ u ∈ r.moving, b ≤ r.height sqrt vals (Expr.point sqrt vals u.point) ∧
      (b = r.height sqrt vals (Expr.point sqrt vals u.point) →
        r.Exposed sqrt vals r.moving (Expr.point sqrt vals u.point)) := by
    intro u hu
    rcases m u hu with good | good
    · obtain ⟨eq,hit⟩ := on_line sqrt params nr hu (tag sqrt params hu) good
      exact ⟨le_of_eq eq.symm,fun _ => hit⟩
    · have p := Expr.pos sqrt params good
      rw [value] at p
      have p' := OrderedAdd.sub_pos_iff.mp p
      exact ⟨le_of_lt p',fun eq => False.elim (lt_irrefl (eq ▸ p'))⟩
  have upper : ∀ u ∈ r.leaf.fixed, r.height sqrt vals (Expr.point sqrt vals u.point) ≤ b ∧
      (r.height sqrt vals (Expr.point sqrt vals u.point) = b →
        r.Exposed sqrt vals r.fixed (Expr.point sqrt vals u.point)) := by
    intro u hu
    obtain ⟨p,hp,eq⟩ := convert _ _ _ hu
    have hp' : p ∈ r.fixed := hp
    rw [← eq]
    rcases f p hp' with good | good
    · obtain ⟨eq,hit⟩ := on_line sqrt params nr hp' (local_tag sqrt params hp) good
      exact ⟨le_of_eq eq,fun _ => hit⟩
    · have pos : 0 < -Expr.eval sqrt vals (r.test p.point) := Expr.pos sqrt params good
      rw [value] at pos
      unfold b
      grind
  have le : b ≤ dot n q := by
    refine (Hull.section_lower (n:=n) (Q:=fun _ => True) h ?_).1
    rintro _ ⟨p,e,rfl⟩
    exact ⟨(lower p e).1,fun _ => .point trivial⟩
  have ge : dot n q ≤ b := by
    apply Hull.ceiling hq
    rintro _ ⟨p,e,rfl⟩
    exact (upper p e).1
  rcases g with g|g
  · refine (Hull.section_lower (n:=n) (r:=b) h ?_).2 (le_antisymm le ge)
    rintro _ ⟨p,e,rfl⟩
    exact ⟨(lower p e).1,fun h => (lower p e).2 h (List.all_eq_true.mpr g)⟩
  · refine (Hull.section_upper (n:=n) (r:=b) hq ?_).2 (le_antisymm ge le)
    rintro _ ⟨p,e,rfl⟩
    exact ⟨(upper p e).1,fun h => (upper p e).2 h (List.all_eq_true.mpr g)⟩

end Ref.Sweep.Collapsed.Rule
end Bloom.Cert
