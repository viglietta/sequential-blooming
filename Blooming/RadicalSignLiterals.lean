import Blooming.RadicalSignEval

namespace Bloom.Search.RealSpace.Radical

def Allowed (s : List ℚ) (a : ℚ) := a ∈ (-1 :: 0 :: 1 :: s)

def Code.Uses (s : List ℚ) : Code → Prop
  | .lit q => Allowed s q
  | .add a b | .sub a b | .mul a b => a.Uses s ∧ b.Uses s
  | .choose c l z h => c.Uses s ∧ l.Uses s ∧ z.Uses s ∧ h.Uses s

variable {s l : List ℚ}

theorem zero_ok (s) : Allowed s 0 := by simp [Allowed]
theorem one_ok (s) : Allowed s 1 := by simp [Allowed]
theorem neg_ok (s) : Allowed s (-1) := by simp [Allowed]
theorem mem_ok {q} (h : q ∈ s) : Allowed s q := by simp [Allowed,h]

namespace C
def Uses (s : List ℚ) : {l : List ℚ} → C l → Prop
  | [], .base a => a.code.Uses s
  | _::_, .pair a b => a.Uses s ∧ b.Uses s

theorem lit_uses {a} (h : Allowed s a) : (lit l a).Uses s := by
  induction l generalizing a with
  | nil => exact h
  | cons _ _ ih => exact ⟨ih h,ih (zero_ok s)⟩

theorem root_uses (a) : (root l a).Uses s := by
  induction l with
  | nil => exact zero_ok s
  | cons q l ih =>
    rw [root]
    split
    · exact ⟨lit_uses (zero_ok s),lit_uses (one_ok s)⟩
    · exact ⟨ih,lit_uses (zero_ok s)⟩

variable {a b : C l}

theorem Uses.add (x : a.Uses s) (y : b.Uses s) : (a.add b).Uses s := by
  induction a with
  | base => cases b; exact ⟨x,y⟩
  | pair _ _ u v => cases b; exact ⟨u x.1 y.1,v x.2 y.2⟩

theorem Uses.sub (x : a.Uses s) (y : b.Uses s) : (a.sub b).Uses s := by
  induction a with
  | base => cases b; exact ⟨x,y⟩
  | pair _ _ u v => cases b; exact ⟨u x.1 y.1,v x.2 y.2⟩

theorem Uses.pick {t : Gate} (x : a.Uses s) (h : t.code.Uses s) (y : b.Uses s) :
    (a.pick t b).Uses s := by
  induction a with
  | base => cases b; exact ⟨h,x,y,x⟩
  | pair _ _ u v => cases b; exact ⟨u x.1 y.1,v x.2 y.2⟩

theorem Uses.scale {q} (x : a.Uses s) (h : q ∈ s) : (a.scale (rad q)).Uses s := by
  induction a with
  | base =>
    refine ⟨x,?_⟩
    change Allowed s (rad q)
    unfold rad
    split
    · exact zero_ok _
    · exact mem_ok h
  | pair _ _ u v => exact ⟨u x.1,v x.2⟩

theorem Uses.mul (x : a.Uses s) (y : b.Uses s) (h : l ⊆ s) : (a.mul b).Uses s := by
  induction a with
  | base => cases b; exact ⟨x,y⟩
  | @pair q l _ _ u v =>
    cases b
    have t : l ⊆ s := fun a e => h (List.mem_cons_of_mem _ e)
    have m : q ∈ s := h List.mem_cons_self
    exact ⟨(u x.1 y.1 t).add ((v x.2 y.2 t).scale m),(u x.1 y.2 t).add (v x.2 y.1 t)⟩

theorem Uses.sign (x : a.Uses s) (h : l ⊆ s) : a.sign.code.Uses s := by
  induction l with
  | nil => cases a; exact ⟨x,neg_ok s,zero_ok s,one_ok s⟩
  | cons q l ih =>
    cases a with
    | pair u v =>
      have t : l ⊆ s := fun b e => h (List.mem_cons_of_mem _ e)
      have m : q ∈ s := h List.mem_cons_self
      have hu := ih x.1 t
      have hv := ih x.2 t
      rw [C.sign]
      split
      · exact hu
      · have hd := ih ((x.1.mul x.1 t).sub ((x.2.mul x.2 t).scale m)) t
        exact ⟨hd,hv,⟨⟨hu,hv⟩,zero_ok s,hu,zero_ok s⟩,hu⟩
end C
end Bloom.Search.RealSpace.Radical
