import Blooming.AxisCheck
namespace Bloom.Cert.Ref.Axes
open Expr
noncomputable section
abbrev Data := Slot → ℝ
variable {p q : Data} {g : Group}
def same (p q : Data) : Prop := ∀ i, perturb i = false → p i = q i
def result (p : Data) (z : Bool) := eval realRoot p (line (site z))

theorem limited {v : Fixed} {x : ℝ} {l r : Int} (h : v.Holds x)
    (w : range v l r = true) : (l:ℝ) < 1000*x ∧ 1000*x < (r:ℝ) := by
  obtain ⟨ok,y⟩ := Bool.and_eq_true _ _ |>.mp w
  obtain ⟨a,b⟩ := of_decide_eq_true y
  obtain ⟨c,d⟩ := h ok
  have i : (l:ℝ)*10^47 < x*(grid:ℝ) := lt_of_lt_of_le (by exact_mod_cast a) c
  have j : x*(grid:ℝ) < (r:ℝ)*10^47 := lt_of_le_of_lt d (by exact_mod_cast b)
  norm_num [grid] at i j
  constructor <;> linarith

theorem probes_fit {x : Param → ℝ} (h : Brackets bounds x) (i : Slot) :
    (near i).Holds (eval realRoot x (probes i) * (grid:ℝ)) := by
  obtain ⟨ok,w⟩ := Bool.and_eq_true _ _ |>.mp (probes_check i)
  obtain ⟨l,r⟩ := of_decide_eq_true w
  obtain ⟨a,b⟩ := sound realRoot h (probes i) ok
  exact ⟨le_trans (by exact_mod_cast l) a,le_trans b (by exact_mod_cast r)⟩

theorem span {v : Form} {i : Slot} {l r : Int} (hp : Brackets (domain g) p)
    (hq : Brackets (domain g) q) (eq : ∀ j, j ≠ i → p j = q j)
    (w : range (slope (domain g) i v) l r = true) :
    ∃ d : ℝ, ((l:ℝ) < 1000*d ∧ 1000*d < (r:ℝ)) ∧
      eval realRoot p v - eval realRoot q v = d*(p i-q i) := by
  obtain ⟨d,e,j⟩ := divided v hp hq eq ((Bool.and_eq_true _ _ |>.mp w).1)
  exact ⟨d,limited e w,j⟩

theorem steps (hp : Brackets (domain g) p) (hq : Brackets (domain g) q) (eq : same p q)
    (z : Bool) : ∃ a b c : ℝ, |a| ≤ 2/5 ∧ (-3 ≤ b ∧ b ≤ -1) ∧ |c| ≤ 2/5 ∧
      result p z - result q z = a*(p .a-q .a)+b*(p .b-q .b)+c*(p .c-q .c) := by
  let x : Data := fun i => if i = .a then q i else p i
  let y : Data := fun i => if i = .c then p i else q i
  have hx : Brackets (domain g) x := by
    intro i;unfold x;split
    · exact hq i
    · exact hp i
  have hy : Brackets (domain g) y := by
    intro i;unfold y;split
    · exact hp i
    · exact hq i
  have s := sensitivity_check g z
  simp only [sensitivity,Bool.and_eq_true] at s
  obtain ⟨a,u,j⟩ := span hp hx (by intro i ne; simp [x,ne]) s.1.1
  obtain ⟨b,v,k⟩ := span hx hy (by
    intro i ne; cases i <;> first | rfl | contradiction | exact eq _ rfl) s.1.2
  obtain ⟨c,w,t⟩ := span hy hq (by intro i ne; simp [y,ne]) s.2
  change result p z-result x z = a*(p .a-q .a) at j
  change result x z-result y z = b*(p .b-q .b) at k
  change result y z-result q z = c*(p .c-q .c) at t
  norm_num at u v w
  refine ⟨a,b,c,abs_le.mpr ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  linarith only [j,k,t]

def base (p : Data) (g : Group) (i : Slot) : ℝ :=
  if perturb i then (base10 g i:ℝ)/10 else p i

theorem base_fit (hp : Brackets (domain g) p) :
    Brackets (fixed g) (base p g) ∧ Brackets (domain g) (base p g) ∧
    same p (base p g) ∧ ∀ i, |p i-base p g i| ≤ 1/10000 := by
  have aux (i : Slot) :
      (fixed g i).Holds (base p g i*grid) ∧ (domain g i).Holds (base p g i*grid) ∧
      |p i-base p g i| ≤ 1/10000 := by
    have h := hp i
    by_cases e : perturb i = true
    · simp [Box.Holds,domain,fixed,const,base,e] at h ⊢
      norm_num [grid] at h ⊢
      rw [abs_le]
      repeat' apply And.intro
      all_goals linarith
    · simp [domain,fixed,base,e] at h ⊢
      exact h
  exact ⟨fun i => (aux i).1,fun i => (aux i).2.1, fun i hi => by simp [base,hi],
    fun i => (aux i).2.2⟩

private theorem prod {x a r b : ℝ} (h : |x| ≤ a) (k : |r| ≤ b) : |x*r| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem near_level (hp : Brackets (domain g) p) (z : Bool) :
    |1000*result p z-(level g z:ℝ)| < 7/5 := by
  obtain ⟨f,h,s,d⟩ := base_fit hp
  obtain ⟨a,b,c,u,v,w,t⟩ := steps hp h s z
  have l := limited (sound realRoot f _) (level_check g z)
  change _ < 1000*result (base p g) z ∧ 1000*result (base p g) z < _ at l
  push_cast at l
  have a' := abs_le.mp (prod u (d .a))
  have b' := abs_le.mp (prod (show |b| ≤ 3 by rw [abs_le];constructor <;> linarith) (d .b))
  have c' := abs_le.mp (prod w (d .c))
  rw [abs_lt]
  constructor <;> linarith only [a',b',c',t,l]

def rank : Group → Nat
  | .Y => 0
  | .selector => 1
  | .aux => 2
  | .X => 3

theorem between {k : Group} (hp : Brackets (domain g) p) (hq : Brackets (domain k) q)
    (lt : rank g < rank k) (z : Bool) : 15/1000 < result p z - result q z := by
  have sep : level k z + 18 ≤ level g z := by
    cases z <;> cases g <;> cases k <;> first | decide | (simp [rank] at lt)
  have sepr : (level k z:ℝ) + 18 ≤ level g z := by exact_mod_cast sep
  linarith only [sepr,abs_lt.mp (near_level hp z),abs_lt.mp (near_level hq z)]

theorem within_group {δ : ℝ} (hp : Brackets (domain g) p) (hq : Brackets (domain g) q)
    (eq : same p q) (pos : 0 < δ) (lo : δ ≤ q .b-p .b)
    (x : |p .a-q .a| ≤ δ/2500) (y : |p .c-q .c| ≤ δ/2500) (z : Bool) :
    999*δ/1000 < result p z - result q z := by
  obtain ⟨a,b,c,u,v,w,t⟩ := steps hp hq eq z
  have h := mul_le_mul_of_nonneg_right v.2 (pos.le.trans lo)
  linarith only [pos,lo,h,(abs_le.mp (prod u x)).1,(abs_le.mp (prod w y)).1,t]

def val (p : Data) (x : Form) := eval realRoot p x
def height (p : Data) (r : ℝ) := -(r * val p A + val p C) / val p B

theorem values (hp : Brackets (domain g) p) :
    (2625 < val p det ∧ val p det < 2626) ∧
    (-120/1000 < val p A ∧ val p A < -70/1000) ∧
    (44/100 < val p B ∧ val p B < 70/100) ∧
    (58 < val p C ∧ val p C < 93) ∧
    (167/1000 < -val p A/val p B ∧ -val p A/val p B < 168/1000) ∧
    (788 < -val p C/val p A ∧ -val p C/val p A < 792) := by
  have ok := valid_check g
  simp only [valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨d,a⟩,b⟩,c⟩,m⟩,z⟩ := ok
  have h := limited (sound realRoot hp _) d
  have i := limited (sound realRoot hp _) a
  have j := limited (sound realRoot hp _) b
  have k := limited (sound realRoot hp _) c
  have l := limited (sound realRoot hp _) m
  have t := limited (sound realRoot hp _) z
  change _ < 1000*(-val p A/val p B) ∧ 1000*(-val p A/val p B) < _ at l
  change _ < 1000*(-val p C/val p A) ∧ 1000*(-val p C/val p A) < _ at t
  norm_num only [Int.cast_ofNat,Int.cast_neg] at h i j k l t
  unfold val at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem affine (p : Data) (r : ℝ) :
    44 * height p r = (832-r) * result p false + (r-788) * result p true := by
  have e (z : Bool) : result p z = -((site z:ℝ)*val p A+val p C)/val p B := rfl
  rw [e,e,height]
  norm_num [site]
  ring

theorem gap {r b : ℝ} (l : 788 ≤ r) (u : r ≤ 832)
    (w : ∀ z, b < result p z-result q z) : b < height p r - height q r := by
  rcases l.eq_or_lt with e|e
  · subst r;linarith only [affine p 788,affine q 788,w false]
  have t := mul_le_mul_of_nonneg_left (w false).le (sub_nonneg.mpr u)
  linarith only [affine p r,affine q r,t,mul_lt_mul_of_pos_left (w true) (sub_pos.mpr e)]

theorem ordered {k : Group} {δ r : ℝ} (hp : Brackets (domain g) p)
    (hq : Brackets (domain k) q) (eq : same p q) (l : 788 ≤ r) (u : r ≤ 832)
    (pos : 0 < δ) (tiny : δ ≤ 1/10000)
    (seq : rank g < rank k ∨ (g = k ∧ δ ≤ q .b-p .b ∧
      |p .a-q .a| ≤ δ/2500 ∧ |p .c-q .c| ≤ δ/2500)) :
    999*δ/1000 < height p r - height q r := by
  apply gap l u
  intro z
  rcases seq with lt|⟨rfl,i,j,m⟩
  · linarith only [between hp hq lt z,tiny]
  · exact within_group hp hq eq pos i j m z

end
end Bloom.Cert.Ref.Axes
