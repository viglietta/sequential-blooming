import Blooming.CompactSide

namespace Bloom.Compact
open Logic (Pair Reg Word encode read)
open Digits (Column)
variable {m n : Nat} {α : Type}

def solution (G : Net m) (a b : Word m) (x : Node m) : Side m G.length → Bool
  | .inl (j,p) => fill (required (G.get j) - infl (raw x) (G.get j)) p
  | .inr (.inl (i,false)) => !x (first m) && (raw x i == a i)
  | .inr (.inl (i,true)) => !x (second m) && (raw x i == b i)
  | .inr (.inr _) => !x (first m) && !x (second m)

theorem pin_rule (t x y h : Bool) :
    t.toNat + ((x == !y).toNat + h.toNat) = 1 ↔
      (t = true → x = y) ∧ h = (!t && (x == y)) := by
  cases t <;> cases x <;> cases y <;> cases h <;> decide

theorem tag_rule (t d h : Bool) : t.toNat + (d.toNat + h.toNat) = 1 ↔
    (t = true → d = false) ∧ h = (!t && !d) := by
  cases t <;> cases d <;> cases h <;> decide

section
variable (w : α → Bool) (p : Pair (m+2) → α) (s : Side m n → α)
    (x : Node m) (hp : w ∘ p = encode x)

include hp
theorem gate_value (v : SingleCut.Marked.Node (Fin m)) (j : Fin n) :
    Column.value w (gateCol p s j v) = infl (raw x) v +
      (w (s (.inl (j,false)))).toNat + (w (s (.inl (j,true)))).toNat := by
  have h (l : Pair m) : w (port p l) = SignedLocal.ports (raw x) l :=
    congrFun hp (pos l.1,l.2)
  cases v <;> simp only [gateCol,Column.value,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil,h,infl,SignedLocal.score] <;> omega

theorem tag_iff :
    Column.value w (tagCol p s) = 1 ↔
      (x (first m) = true → x (second m) = false) ∧
      w (s (.inr (.inr ()))) = (!x (first m) && !x (second m)) := by
  have h (i) : w (p (i,true)) = x i := by simpa [encode] using congrFun hp (i,true)
  simp only [tagCol,Column.value,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,Nat.add_zero,h,tag_rule]

theorem pin_iff (d : Bool) (a : Word m) (i : Fin m) :
    Column.value w (pinCol p s d a i) = 1 ↔
      (x (tag m d) = true → raw x i = a i) ∧
      w (s (.inr (.inl (i,d)))) = (!x (tag m d) && (raw x i == a i)) := by
  have h (j) : w (p (j,true)) = x j := by simpa [encode] using congrFun hp (j,true)
  have u : w (p (pos i,!(a i))) = (raw x i == !(a i)) := congrFun hp _
  simp only [pinCol,Column.value,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,Nat.add_zero,h,u,pin_rule]

end

section
variable (G : Net m) (a b : Word m) (p : Pair (m+2) → α) (s : Side m G.length → α)
    (w : α → Bool)

theorem side_sound (hit : Hits w (side G a b p s)) :
    w ∘ p = encode (read (w ∘ p)) ∧ Valid G a b (read (w ∘ p)) := by
  obtain ⟨⟨⟨⟨t,r⟩,g⟩,u⟩,v⟩ := (hits_side G a b p s w).mp hit
  refine ⟨r,?_,((tag_iff w p s _ r).mp t).1,?_,?_⟩
  · intro z hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
    apply (gap _ _).2.mp
    specialize g j
    rw [gate_value w p s _ r] at g
    have := (w (s (.inl (j,false)))).toNat_le
    have := (w (s (.inl (j,true)))).toNat_le
    omega
  · intro h
    exact funext fun i => ((pin_iff w p s _ r false a i).mp (u i)).1 h
  intro h
  exact funext fun i => ((pin_iff w p s _ r true b i).mp (v i)).1 h

theorem side_complete (x : Node m) (ok : Valid G a b x)
    (hp : w ∘ p = encode x) (hs : w ∘ s = solution G a b x) :
    Hits w (side G a b p s) := by
  apply (hits_side G a b p s w).mpr
  refine ⟨⟨⟨⟨(tag_iff w p s x hp).mpr ⟨ok.2.1,congrFun hs _⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [hp,Digits.read_encode]
  · intro j
    rw [gate_value w p s _ hp]
    obtain ⟨h,k⟩ := gap (raw x) (G.get j)
    have hh := k.mpr (ok.1 _ (List.get_mem G j))
    have f (z : Bool) : w (s (.inl (j,z))) =
        fill (required (G.get j) - infl (raw x) (G.get j)) z :=
      congrFun hs (.inl (j,z))
    rw [f,f,Nat.add_assoc,fill_ok _ (by omega)]
    omega
  · exact fun i => (pin_iff w p s x hp false a i).mpr
      ⟨fun h => congrFun (ok.2.2.1 h) i,congrFun hs _⟩
  exact fun i => (pin_iff w p s x hp true b i).mpr
      ⟨fun h => congrFun (ok.2.2.2 h) i,congrFun hs _⟩

end
end Bloom.Compact
