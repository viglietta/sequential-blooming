import Blooming.RadicalSignTower

namespace Bloom.Search.RealSpace.Radical
variable {l : List ℚ}

theorem C.sign_ok (a : C l) : a.sign.value = sgn a.val := by
  induction l with
  | nil =>
    cases a with
    | base x => exact x.sign_ok
  | cons q l ih =>
    cases a with
    | pair u v =>
      rw [C.sign,C.val]
      split
      · next h =>
        rw [Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast h),mul_zero,add_zero]
        exact ih _
      · next h =>
        apply Gate.combine_ok (ih u)
        · rw [ih v,scaled (Real.sqrt_pos.mpr (by exact_mod_cast lt_of_not_ge h))]
        · rw [ih,C.diff_val]

structure Frac (l : List ℚ) where
  num : C l
  den : C l
  positive : 0 < den.val

namespace Frac
noncomputable def val (x : Frac l) : ℝ := x.num.val / x.den.val

def of (u : C l) : Frac l := ⟨u,C.lit l 1,by simp⟩
def add (x y : Frac l) : Frac l :=
  ⟨(x.num.mul y.den).add (x.den.mul y.num),x.den.mul y.den,by
    rw [C.mul_val]; exact mul_pos x.positive y.positive⟩
def sub (x y : Frac l) : Frac l :=
  ⟨(x.num.mul y.den).sub (x.den.mul y.num),x.den.mul y.den,by
    rw [C.mul_val]; exact mul_pos x.positive y.positive⟩
def mul (x y : Frac l) : Frac l :=
  ⟨x.num.mul y.num,x.den.mul y.den,by
    rw [C.mul_val]; exact mul_pos x.positive y.positive⟩

def inv (x : Frac l) : Frac l :=
  ⟨x.num.mul x.den,(x.num.mul x.num).pick x.num.sign (C.lit l 1),by
    simp only [C.pick_val,C.sign_ok,sgn_zero_iff,C.lit_val,C.mul_val]
    split
    · norm_num
    · exact mul_self_pos.mpr ‹_›⟩

@[simp] theorem of_val (u : C l) : (of u).val = u.val := by simp [val,of]

@[simp] theorem add_val (x y : Frac l) : (x.add y).val = x.val+y.val := by
  simp only [val,add,C.add_val,C.mul_val]
  rw [div_add_div _ _ x.positive.ne' y.positive.ne']

@[simp] theorem sub_val (x y : Frac l) : (x.sub y).val = x.val-y.val := by
  simp only [val,sub,C.sub_val,C.mul_val]
  rw [div_sub_div _ _ x.positive.ne' y.positive.ne']

@[simp] theorem mul_val (x y : Frac l) : (x.mul y).val = x.val*y.val := by
  simp only [val,mul,C.mul_val,div_mul_div_comm]

@[simp] theorem inv_val (x : Frac l) : x.inv.val = x.val⁻¹ := by
  simp only [val,inv,C.mul_val,C.pick_val,C.sign_ok,sgn_zero_iff,C.lit_val,inv_div]
  split
  · next e => simp [e]
  · next e => field_simp

theorem sign_ok (x : Frac l) : x.num.sign.value = sgn x.val := by
  rw [C.sign_ok,val,div_eq_mul_inv,scaled (inv_pos.mpr x.positive)]

end Frac
end Bloom.Search.RealSpace.Radical
