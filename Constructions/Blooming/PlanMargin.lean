import Blooming.PlanRead

namespace Bloom.Plan
open Logic Reading
noncomputable section
variable {m : Nat} {A : Type} [DecidableEq A] {t : Test m A}
    {f : Word m} {i : A} {a : A → Bool}

theorem right_pair (b : Bounds t) (f : Word m) (i : A) (a : A → Bool)
    {z : ℝ} (l : 0 ≤ z) (u : z ≤ 1) (p : Phase) :
    1/8 ≤ (scene t f i a p z).right := by
  have s (c : Bool) : 1/8 ≤ (ideal t p (Logic.put c f f (Spare.keep i a))).right := by
    apply Reading.lower (margins b p _).2.1
    rw [(middle b _).1]
    cases c <;> exact le_rfl
  have x : 1/8 ≤ (ideal t p (loaded f i a)).right := s false
  have y : 1/8 ≤ (ideal t p (excess f i a)).right := s true
  change 1/8 ≤ mix z _ _
  unfold mix
  linarith [mul_le_mul_of_nonneg_left x (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left y l]

def Good (t : Test m A) (f : Word m) (i : A) (a : A → Bool) (b : Phase) (z : ℝ) :=
  (scene t f i a b z).large ∧ InRange t (level t f i a z)

theorem clears (b : Bounds t) (p : Spare.Prepared t f i a)
    {z : ℝ} (l : (pause t i:ℝ) ≤ z) (u : z ≤ 1) :
    Good t f i a .ordinary z ∧ (z = (pause t i : ℝ) → Good t f i a .entry z) := by
  obtain ⟨h,k,n,r⟩ := p.inputs b
  obtain ⟨loS,_,left0,_,_,_,onRoute,_⟩ := Pause.one_pause h k n r
  rw [pause_value] at l ⊢
  obtain ⟨lowZ,highZ,ll,hh⟩ := onRoute z _ (.inl ⟨l,u,rfl⟩)
  have q := right_pair b f i a (le_trans loS.le l) u
  have band : InRange t (level t f i a z) := by
    rw [level_eq p]
    unfold InRange
    constructor <;> linarith only [ll,hh]

  have up : 1/8 ≤ stopMark t - level t f i a z := by
    rw [level_eq p,stopping];exact highZ
  constructor
  · refine ⟨⟨?_,q _,?_⟩,band⟩
    · rw [left_eq p]
      simp only [lo,Lm]
      push_cast
      unfold Pause.Lm Pause.A at lowZ
      linarith only [lowZ]
    · rw [top_eq];exact up
  · intro e
    refine ⟨⟨?_,q _,?_⟩,band⟩
    · rw [left_eq p,e]
      simp only [lo,Le]
      push_cast
      unfold Pause.Le at left0
      linarith only [left0]
    · rw [top_eq];exact up

structure Sample (t : Test m A) (f : Word m) (i : A) (a : A → Bool)
    (r : Rates) (b : Phase) (z : ℝ) where
  L : ℝ
  R : ℝ
  q : ℝ
  g : ℝ
  c : ℝ
  tip : Tip t r (level t f i a z) q g
  drift : |(c-r.c₀)*q| ≤ r.ε/1000
  left : Reads (scene t f i a b z).left L
  right : Reads (scene t f i a b z).right R

variable {r : Rates} {g : Phase} {z : ℝ}

def Sample.clear (s : Sample t f i a r g z) :=
  -0.60*(M t:ℝ)*r.ε < s.q ∧ s.q < -0.20*(M t:ℝ)*r.ε ∧
  0 < s.L ∧ 0 < s.R ∧ s.g + s.c*s.q < 0

theorem Sample.safe (s : Sample t f i a r g z) (b : Bounds t)
    (phase : g ≠ .exit) (h : Good t f i a g z) : s.clear := by
  have band := s.tip.band b h.2
  refine ⟨band.1,band.2,s.left.positive h.1.1,s.right.positive h.1.2.1,?_⟩
  have margin : 1/8 ≤ stopMark t - level t f i a z := by
    have k := h.1.2.2
    rw [top_eq] at k
    cases g <;> first | exact k | contradiction
  have sense : Reads (stopMark t - level t f i a z) (-(s.g+s.c*s.q)) := by
    have ep := r.positive
    have hp := mul_le_mul_of_nonneg_right r.ks_lo ep.le
    refine ⟨r.ks*r.ε,by nlinarith,?_⟩
    have k := abs_le.mp s.tip.lateral
    unfold span at k
    rw [abs_le]
    constructor <;> linarith [abs_le.mp s.drift,abs_le.mp s.tip.direct]
  exact neg_pos.mp (sense.positive margin)

end
end Bloom.Plan
