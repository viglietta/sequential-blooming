import Blooming.RootCheck

namespace Bloom.Cert.Ref.Tangent
open Set
noncomputable section
local instance : Fintype Param :=
  Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

abbrev Point := Param → ℝ
def T (x : Point) (j : Param) := Expr.eval realRoot x (improve j)
def center (i : Param) : ℝ := ((centerTick i:ℝ)*10^18)/(grid:ℝ)
def region : Set Point := {x | Brackets bounds x}
def rad : ℝ := (10:ℝ)^22/(grid:ℝ)
theorem scale_pos : (0:ℝ) < grid := by norm_num [grid]
theorem center_scaled (i : Param) :
    center i * (grid:ℝ) = (centerTick i:ℝ)*10^18 := div_mul_cancel₀ _ scale_pos.ne'
theorem middle : Brackets mid center := by
  intro i
  norm_num [mid,const,Box.Holds,center_scaled]

theorem within (x : Point) : x ∈ region ↔ dist x center ≤ rad := by
  unfold region
  rw [dist_pi_le_iff (show 0 ≤ rad from div_nonneg (by positivity) scale_pos.le)]
  change (∀ i, (bounds i).Holds (x i * (grid:ℝ))) ↔ _
  apply forall_congr'
  intro i
  rw [Real.dist_eq,rad,le_div_iff₀ scale_pos,← abs_of_pos scale_pos,← abs_mul,
    sub_mul,center_scaled,abs_le,abs_of_pos scale_pos]
  simp only [Box.Holds,bounds,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem small {p : Fixed} {r : Int} {x : ℝ} (h : p.Holds x) (k : narrow p r = true) :
    |x| * (grid:ℝ) ≤ (r:ℝ) := by
  obtain ⟨ok,le⟩ := Bool.and_eq_true _ _ |>.mp k
  obtain ⟨a,b⟩ := of_decide_eq_true le
  obtain ⟨l,u⟩ := h ok
  rw [← abs_of_pos scale_pos,← abs_mul,abs_le]
  exact ⟨(by exact_mod_cast a : -(r:ℝ) ≤ (p.val.lo:ℝ)).trans l,
    u.trans (by exact_mod_cast b)⟩

theorem center_close : dist (T center) center ≤ rad/10 := by
  have h : 0 < rad := div_pos (by positivity) scale_pos
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have a := small (Expr.sound realRoot middle (err i)) (center_check i)
  rw [Real.dist_eq]
  change |center i - Expr.eval realRoot center (err i) - center i| ≤ rad / 10
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,
    rad,div_right_comm,le_div_iff₀ scale_pos]
  norm_num at a ⊢
  exact a

theorem one {x y : Point} (hx : x ∈ region) (hy : y ∈ region)
    (i : Param) (same : ∀ j, j ≠ i → x j = y j) (j : Param) :
    |T x j-T y j| ≤ |x i-y i|/10 := by
  have k := secant_check i j
  obtain ⟨d,h,e⟩ := Expr.divided (improve j) (b:=bounds) (x:=x) (y:=y) hx hy same
    ((Bool.and_eq_true _ _ |>.mp k).1)
  have a := small h k
  have r : |d| ≤ 1/10 := by norm_num [grid] at a;linarith
  rw [T,T,e,abs_mul]
  linarith [mul_le_mul_of_nonneg_right r (abs_nonneg (x i-y i))]

theorem contract {x y : Point} (hx : x ∈ region) (hy : y ∈ region) :
    dist (T x) (T y) ≤ 3/10*dist x y := by
  let a : Point := fun i => if i = .u then y i else x i
  let b : Point := fun i => if i = .h then x i else y i
  have ha : a ∈ region := by
    intro i;unfold a;split
    · exact hy i
    · exact hx i
  have hb : b ∈ region := by
    intro i;unfold b;split
    · exact hx i
    · exact hy i
  have dn := dist_nonneg (x:=x) (y:=y)
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  rw [Real.dist_eq]
  have c (i : Param) : |x i-y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  have p := one hx ha .u (by intro i h;cases i <;> first | rfl | contradiction) j
  have q := one ha hb .y (by intro i h;cases i <;> first | rfl | contradiction) j
  have r := one hb hy .h (by intro i h;cases i <;> first | rfl | contradiction) j
  change _ ≤ |x .u-y .u|/10 at p
  change _ ≤ |x .y-y .y|/10 at q
  change _ ≤ |x .h-y .h|/10 at r
  apply (abs_sub_le _ (T a j) _).trans
  linarith only [p,q,r,c .u,c .y,c .h,abs_sub_le (T a j) (T b j) (T y j)]

theorem compact_fixed {X : Type} [MetricSpace X] {region : Set X} {T : X → X}
    {center : X} (cm : center ∈ region) (compact : IsCompact region)
    (maps : MapsTo T region region)
    (contract : ∀ {x y}, x ∈ region → y ∈ region → dist (T x) (T y) ≤ dist x y/2) :
    ∃! x, x ∈ region ∧ T x = x := by
  have cd : ContinuousOn (fun x => dist x (T x)) region := by
    rw [Metric.continuousOn_iff]
    intro x hx ε e
    refine ⟨ε/2,by positivity,fun y hy near => ?_⟩
    change dist y x < ε/2 at near
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [e,near,contract hy hx,dist_triangle y x (T y),
      dist_triangle x (T x) (T y), dist_triangle x y (T x), dist_triangle y (T y) (T x),
      dist_comm (T x) (T y),dist_comm x y]
  obtain ⟨x,hx,j⟩ := compact.exists_isMinOn ⟨center,cm⟩ cd
  have self : T x = x := by
    have w : dist x (T x) ≤ dist (T x) (T (T x)) := j (maps hx)
    exact (dist_eq_zero.mp (by linarith [contract hx (maps hx), dist_nonneg (x:=x) (y:=T x)] :
      dist x (T x) = 0)).symm
  refine ⟨x,⟨hx,self⟩,fun y h => ?_⟩
  have a := contract h.1 hx
  rw [h.2,self] at a
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x:=y) (y:=x)])

theorem fixed : ∃! x, x ∈ region ∧ T x = x := by
  have cm : center ∈ region := (within _).mpr (by
    rw [dist_self];exact div_nonneg (by positivity) scale_pos.le)
  have compact : IsCompact region := by
    let I (i : Param) := Icc (((bounds i).lo:ℝ)/grid) (((bounds i).hi:ℝ)/grid)
    have e : region = {x : Point | ∀ i, x i ∈ I i} := by
      ext x
      change (∀ i, (bounds i).Holds (x i * (grid:ℝ))) ↔ ∀ i, x i ∈ I i
      simp [Box.Holds,I,div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
    rw [e]
    exact isCompact_pi_infinite fun _ => isCompact_Icc
  have maps : MapsTo T region region := by
    intro x hx
    rw [within]
    have z := contract hx cm
    linarith only [dist_triangle (T x) (T center) center,z,center_close,(within x).mp hx,
      dist_nonneg (x:=x) (y:=center)]
  apply compact_fixed cm compact maps
  intro x y a b
  linarith only [contract a b,dist_nonneg (x:=x) (y:=y)]

def Zero (x : Point) : Prop :=
  Expr.eval realRoot x q = 0 ∧ Expr.eval realRoot x g = 0 ∧ Expr.eval realRoot x deriv = 0

theorem fixed_iff (x : Point) : T x = x ↔ Zero x := by
  have eq (i : Param) : T x i = x i ↔
      (weights i).1 * Expr.eval realRoot x q +
      (weights i).2.1 * Expr.eval realRoot x g +
      (weights i).2.2 * Expr.eval realRoot x deriv = 0 := by
    change x i - ((_ : ℝ) / ((1000000000000:Int):ℝ)) = x i ↔ _
    rw [sub_eq_self,div_eq_zero_iff,or_iff_left (by norm_num : ((1000000000000:Int):ℝ) ≠ 0)]
    rfl
  rw [funext_iff]
  simp only [eq,Zero]
  generalize Expr.eval realRoot x q = A
  generalize Expr.eval realRoot x g = B
  generalize Expr.eval realRoot x deriv = C
  constructor
  · intro f
    have u := f .u
    have v := f .y
    have z := f .h
    norm_num [weights] at u v z
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩ i; simp

theorem reference_root : ∃! x : Point, Brackets bounds x ∧ Zero x := by
  simp only [← fixed_iff]
  exact fixed

theorem certified : ∃ x : Point, Zero x ∧ Brackets bounds x ∧
    (∀ r ∈ tests, (Expr.row realRoot x r.pose).Transverse) ∧
    (∀ r ∈ barriers, (Expr.window realRoot x r.pose).row.Transverse) := by
  obtain ⟨x,⟨h,z⟩,_⟩ := reference_root
  exact ⟨x,z,h,fun r hr => (order realRoot h r hr).2, fun r hr => (barrier realRoot h r hr).2.1⟩

end
end Bloom.Cert.Ref.Tangent
