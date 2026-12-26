import Blooming.RealSpaceSyntax

namespace Bloom.Search.RealSpace.Radical

def branch (c lo eq hi : ℚ) := if c < 0 then lo else if c = 0 then eq else hi

inductive Code
  | lit (q : ℚ)
  | add (a b : Code)
  | sub (a b : Code)
  | mul (a b : Code)
  | choose (c lo eq hi : Code)

def Code.run : Code → ℚ
  | lit q => q
  | add a b => a.run + b.run
  | sub a b => a.run - b.run
  | mul a b => a.run * b.run
  | choose c lo eq hi => branch c.run lo.run eq.run hi.run

def Code.depth : Code → Nat
  | lit _ => 0
  | add a b | sub a b | mul a b => max a.depth b.depth + 1
  | choose c l z h => max (max c.depth l.depth) (max z.depth h.depth) + 1

structure Gate where
  code : Code
  value : ℚ
  correct : code.run = value

namespace Gate
def lit (q : ℚ) : Gate := ⟨.lit q,q,rfl⟩
def add (a b : Gate) : Gate := ⟨.add a.code b.code,a.value + b.value,by
  rw [Code.run,a.correct,b.correct]⟩
def sub (a b : Gate) : Gate := ⟨.sub a.code b.code,a.value - b.value,by
  rw [Code.run,a.correct,b.correct]⟩
def mul (a b : Gate) : Gate := ⟨.mul a.code b.code,a.value * b.value,by
  rw [Code.run,a.correct,b.correct]⟩
def choose (c lo eq hi : Gate) : Gate :=
  ⟨.choose c.code lo.code eq.code hi.code,branch c.value lo.value eq.value hi.value,by
   rw [Code.run,c.correct,lo.correct,eq.correct,hi.correct]⟩

def sign (a : Gate) := a.choose (.lit (-1)) (.lit 0) (.lit 1)

def combine (a b diff : Gate) := diff.choose b ((a.sub b).choose (.lit 0) a (.lit 0)) a

abbrev depth (a : Gate) := a.code.depth
@[simp] theorem lit_d (q) : (lit q).depth = 0 := rfl
@[simp] theorem add_d (a b) : (add a b).depth = max a.depth b.depth + 1 := rfl
@[simp] theorem sub_d (a b) : (sub a b).depth = max a.depth b.depth + 1 := rfl
@[simp] theorem mul_d (a b) : (mul a b).depth = max a.depth b.depth + 1 := rfl
@[simp] theorem choose_d (c l z h) : (choose c l z h).depth =
    max (max c.depth l.depth) (max z.depth h.depth) + 1 := rfl
theorem sign_d (a : Gate) : a.sign.depth = a.depth + 1 := by simp [sign]
theorem combine_d (a b d : Gate) :
    (combine a b d).depth ≤ max (max a.depth b.depth) d.depth + 3 := by
  simp only [combine,choose_d,lit_d,sub_d]
  omega
end Gate

noncomputable def sgn (x : ℝ) : ℚ := if x < 0 then -1 else if x = 0 then 0 else 1
@[simp] theorem sgn_zero : sgn 0 = 0 := by simp [sgn]
theorem sgn_neg {x : ℝ} (h : x < 0) : sgn x = -1 := by simp [sgn,h]
theorem sgn_pos {x : ℝ} (h : 0 < x) : sgn x = 1 := by simp [sgn,h.not_gt,h.ne']
@[simp] theorem sgn_zero_iff (x : ℝ) : sgn x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sgn_neg h,h.ne]
  · simp [h]
  · simp [sgn_pos h,h.ne']

theorem Gate.sign_ok (a : Gate) : a.sign.value = sgn a.value := by
  simp [Gate.sign,Gate.choose,Gate.lit,branch,sgn]

theorem scaled {x s : ℝ} (h : 0 < s) : sgn (x*s) = sgn x := by
  rcases lt_trichotomy x 0 with e|e|e
  · rw [sgn_neg e,sgn_neg (mul_neg_of_neg_of_pos e h)]
  · simp [e]
  · rw [sgn_pos e,sgn_pos (mul_pos e h)]

private theorem dominates {x y : ℝ} (h : y^2 < x^2) : sgn (x+y) = sgn x := by
  have q := abs_lt.mp (sq_lt_sq.mp h)
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e] at q
    rw [sgn_pos (x:=x+y) (by linarith),sgn_pos (x:=x) (by linarith)]
  · rw [abs_of_nonpos e] at q
    rw [sgn_neg (x:=x+y) (by linarith),sgn_neg (x:=x) (by linarith)]

theorem Gate.combine_ok {a b d : Gate} {x y : ℝ} (u : a.value = sgn x)
    (v : b.value = sgn y) (e : d.value = sgn (x^2-y^2)) :
    (combine a b d).value = sgn (x+y) := by
  change branch d.value b.value (branch (a.value-b.value) 0 a.value 0) a.value = _
  rw [u,v,e]
  rcases lt_trichotomy (x^2) (y^2) with h|h|h
  · rw [sgn_neg (sub_neg.mpr h),add_comm x y,dominates h]
    simp [branch]
  · rw [sub_eq_zero.mpr h,sgn_zero]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|rfl
    · rw [← mul_two,scaled (by norm_num : (0:ℝ) < 2)]
      simp [branch]
    rcases lt_trichotomy y 0 with a|a|a
    · rw [sgn_neg a,sgn_pos (neg_pos.mpr a)]
      norm_num [branch]
    · simp [a,branch]
    · rw [sgn_pos a,sgn_neg (neg_neg_of_pos a)]
      norm_num [branch]
  · rw [sgn_pos (sub_pos.mpr h),dominates h]
    simp [branch]

end Bloom.Search.RealSpace.Radical
