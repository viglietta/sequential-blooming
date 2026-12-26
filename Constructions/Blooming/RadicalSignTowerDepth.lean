import Blooming.RadicalSignTower

namespace Bloom.Search.RealSpace.Radical

namespace C
variable {l : List ℚ}

def depth : {l : List ℚ} → C l → Nat
  | [], .base a => a.depth
  | _::_, .pair a b => max a.depth b.depth

@[simp] theorem base_depth (a : Gate) : (base a).depth = a.depth := rfl
@[simp] theorem pair_depth {q : ℚ} (a b : C l) :
    (pair (q:=q) a b).depth = max a.depth b.depth := rfl

@[simp] theorem lit_depth (l : List ℚ) (q : ℚ) : (lit l q).depth = 0 := by
  induction l generalizing q with
  | nil => rfl
  | cons t l ih => simp [lit,ih]

@[simp] theorem root_depth (l : List ℚ) (q : ℚ) : (root l q).depth = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [root];split <;> simp [ih]

theorem add_depth (a b : C l) : (a.add b).depth ≤ max a.depth b.depth + 1 := by
  induction a with
  | base p => cases b; exact le_rfl
  | pair p q hp hq =>
    cases b with
    | pair u v =>
      simp only [add,pair_depth]
      specialize hp u; specialize hq v
      omega

theorem sub_depth (a b : C l) : (a.sub b).depth ≤ max a.depth b.depth + 1 := by
  induction a with
  | base p => cases b; exact le_rfl
  | pair p q hp hq =>
    cases b with
    | pair u v =>
      simp only [sub,pair_depth]
      specialize hp u; specialize hq v
      omega

theorem scale_depth (a : C l) (t : ℚ) : (a.scale t).depth ≤ a.depth + 1 := by
  induction a with
  | base p => simp [scale]
  | pair p q hp hq => simp only [scale,pair_depth];omega

theorem pick_depth (a b : C l) (t : Gate) :
    (a.pick t b).depth ≤ max t.depth (max a.depth b.depth) + 1 := by
  induction a with
  | base p => cases b; simp only [pick,base_depth,Gate.choose_d];omega
  | pair p q hp hq =>
    cases b with
    | pair u v =>
      simp only [pick,pair_depth]
      specialize hp u; specialize hq v
      omega

theorem mul_depth (a b : C l) : (a.mul b).depth ≤ max a.depth b.depth + 2*l.length + 1 := by
  induction a with
  | base p => cases b; simp [mul]
  | @pair t l p q hp hq =>
    cases b with
    | pair u v =>
      have pu := hp u
      have pv := hp v
      have qu := hq u
      have qv := hq v
      have h := (q.mul v).scale_depth (rad t)
      have h1 := (p.mul u).add_depth ((q.mul v).scale (rad t))
      have h2 := (p.mul v).add_depth (q.mul u)
      simp only [mul,pair_depth,List.length_cons]
      omega

theorem diff_depth (t : ℚ) (a b : C l) :
    (diff t a b).depth ≤ max a.depth b.depth + 2*l.length + 3 := by
  have u := a.mul_depth a
  have v := b.mul_depth b
  have w := (b.mul b).scale_depth (rad t)
  have h := (a.mul a).sub_depth ((b.mul b).scale (rad t))
  unfold diff
  omega

def price (m : Nat) := m*m + 5*m + 1

theorem price_step (m : Nat) : price (m+1) = price m + 2*m + 6 := by
  unfold price
  ring

theorem sign_depth (a : C l) : a.sign.depth ≤ a.depth + price l.length := by
  induction l with
  | nil =>
    cases a with
    | base p => simp [sign,Gate.sign_d,price]
  | cons t l ih =>
    cases a with
    | pair u v =>
      have a := ih u
      have b := ih v
      have d := ih (diff t u v)
      have e := diff_depth t u v
      have c := Gate.combine_d u.sign v.sign (diff t u v).sign
      simp only [sign,pair_depth,List.length_cons,price_step]
      split <;> omega

end C
end Bloom.Search.RealSpace.Radical
