import Blooming.RadicalSignGate

namespace Bloom.Search.RealSpace.Radical

inductive C : List ℚ → Type
  | base (a : Gate) : C []
  | pair {q : ℚ} {l : List ℚ} (u v : C l) : C (q::l)

namespace C
variable {l : List ℚ}

def rad (q : ℚ) := if q ≤ 0 then 0 else q

noncomputable def val : {l : List ℚ} → C l → ℝ
  | [], .base a => a.value
  | q::_, .pair u v => u.val + v.val * Real.sqrt q

def lit : (l : List ℚ) → ℚ → C l
  | [], a => .base (.lit a)
  | _::l,a => .pair (lit l a) (lit l 0)

def root : (l : List ℚ) → ℚ → C l
  | [], _ => .base (.lit 0)
  | q::l,a => if a = q then .pair (lit l 0) (lit l 1) else .pair (root l a) (lit l 0)

def add : {l : List ℚ} → C l → C l → C l
  | [], .base a, .base b => .base (a.add b)
  | _::_, .pair a b, .pair c d => .pair (a.add c) (b.add d)

def sub : {l : List ℚ} → C l → C l → C l
  | [], .base a, .base b => .base (a.sub b)
  | _::_, .pair a b, .pair c d => .pair (a.sub c) (b.sub d)

def scale (t : ℚ) : {l : List ℚ} → C l → C l
  | [], .base a => .base (a.mul (.lit t))
  | _::_, .pair a b => .pair (a.scale t) (b.scale t)

def mul : {l : List ℚ} → C l → C l → C l
  | [], .base a, .base b => .base (a.mul b)
  | q::_, .pair a b, .pair c d =>
    .pair ((a.mul c).add ((b.mul d).scale (rad q))) ((a.mul d).add (b.mul c))

def pick (t : Gate) : {l : List ℚ} → C l → C l → C l
  | [], .base a, .base b => .base (t.choose a b a)
  | _::_, .pair a b, .pair c d => .pair (a.pick t c) (b.pick t d)

def diff (q : ℚ) (u v : C l) := (u.mul u).sub ((v.mul v).scale (rad q))

def sign : {l : List ℚ} → C l → Gate
  | [], .base a => a.sign
  | q::_, .pair u v =>
    if q ≤ 0 then u.sign else Gate.combine u.sign v.sign (diff q u v).sign

@[simp] theorem lit_val (l : List ℚ) (a : ℚ) : (lit l a).val = a := by
  induction l generalizing a with
  | nil => rfl
  | cons q l ih => simp only [lit,val,ih,Rat.cast_zero,zero_mul,add_zero]

theorem root_val {a : ℚ} (h : a ∈ l) : (root l a).val = Real.sqrt a := by
  induction l with
  | nil => contradiction
  | cons q l ih =>
    by_cases e : a = q
    · simp [root,e,val]
    · have w := ih ((List.mem_cons.mp h).resolve_left e)
      simp [root,e,val,w]

@[simp] theorem add_val (a b : C l) : (a.add b).val = a.val + b.val := by
  induction a with
  | base p => cases b; simp [add,val,Gate.add]
  | pair p q hp hq => cases b; simp only [add,val,hp,hq];ring

@[simp] theorem sub_val (a b : C l) : (a.sub b).val = a.val - b.val := by
  induction a with
  | base p => cases b; simp [sub,val,Gate.sub]
  | pair p q hp hq => cases b; simp only [sub,val,hp,hq];ring

@[simp] theorem scale_val (a : C l) (t : ℚ) : (a.scale t).val = a.val*t := by
  induction a with
  | base p => simp [scale,val,Gate.mul,Gate.lit]
  | pair p q hp hq => simp only [scale,val,hp,hq];ring

theorem rad_val (q : ℚ) : (rad q : ℝ) = Real.sqrt q ^ 2 := by
  unfold rad
  split
  · next h => rw [Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast h)];simp
  · next h => rw [Real.sq_sqrt (by exact_mod_cast (lt_of_not_ge h).le)]

@[simp] theorem mul_val (a b : C l) : (a.mul b).val = a.val * b.val := by
  induction a with
  | base p => cases b; simp [mul,val,Gate.mul]
  | pair p q hp hq =>
    cases b
    simp only [mul,val,add_val,scale_val,hp,hq,rad_val]
    ring

theorem pick_val (t : Gate) (a b : C l) :
    (a.pick t b).val = if t.value = 0 then b.val else a.val := by
  induction a with
  | base p =>
    cases b
    rcases lt_trichotomy t.value 0 with h|h|h
    · simp [pick,val,Gate.choose,branch,h,h.ne]
    · simp [pick,val,Gate.choose,branch,h]
    · simp [pick,val,Gate.choose,branch,h.ne',h.not_gt]
  | pair p q hp hq =>
    cases b
    simp only [pick,val,hp,hq]
    split <;> rfl

theorem diff_val (q : ℚ) (a b : C l) :
    (diff q a b).val = a.val^2 - (b.val * Real.sqrt q)^2 := by
  simp only [diff,sub_val,mul_val,scale_val,rad_val]
  ring

end C
end Bloom.Search.RealSpace.Radical
