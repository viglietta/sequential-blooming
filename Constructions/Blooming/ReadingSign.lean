import Blooming.Rotation
import Bloom.Logic

namespace Bloom.Reading
noncomputable section
open Logic

def fraction (u d : ℤ) : ℝ := (u:ℝ)/(d:ℝ)

structure Reads (s a : ℝ) : Prop where
  close : ∃ gain : ℝ, 0 < gain ∧ |a-gain*s| ≤ gain/100

theorem Reads.positive {s a : ℝ} (r : Reads s a) (h : 1/8 ≤ s) : 0 < a := by
  obtain ⟨g,p,w⟩ := r.close
  linarith [(abs_le.mp w).1,mul_le_mul_of_nonneg_left h p.le]

theorem Reads.sign {u d : ℤ} (gap : Gap u d) {a : ℝ} (r : Reads (fraction u d) a) :
    (0 ≤ a ↔ 0 ≤ u) ∧ (0 < a ↔ 0 ≤ u) := by
  obtain ⟨p,h⟩ := gap
  have dp : 0 < (d:ℝ) := by exact_mod_cast p
  rcases h with h|h
  · have q : 1/8 ≤ fraction u d := by
      rw [fraction,le_div_iff₀ dp]
      have t : (d:ℝ) ≤ 8*(u:ℝ) := by exact_mod_cast h
      linarith
    have z := r.positive q
    exact ⟨iff_of_true z.le (by omega),iff_of_true z (by omega)⟩
  · have q : fraction u d ≤ -(1/8) := by
      rw [fraction,div_le_iff₀ dp]
      have t : 8*(u:ℝ) ≤ -(d:ℝ) := by exact_mod_cast h
      linarith
    obtain ⟨g,p',w⟩ := r.close
    have z : a < 0 := by linarith [(abs_le.mp w).2,mul_le_mul_of_nonneg_left q p'.le]
    exact ⟨iff_of_false z.not_ge (by omega),iff_of_false z.not_gt (by omega)⟩

theorem lower {u d : ℤ} (gap : Gap u d) (ok : 0 ≤ u) : 1/8 ≤ fraction u d := by
  have p : 0 < (d:ℝ) := by exact_mod_cast gap.1
  rw [fraction,le_div_iff₀ p]
  have t : (d:ℝ) ≤ 8*(u:ℝ) := by
    obtain ⟨_,_⟩ := gap
    exact_mod_cast (show d ≤ 8*u by omega)
  linarith

inductive Phase where
  | ordinary | entry | exit
  deriving DecidableEq

variable {m : ℕ} {A : Type} (t : Test m A)

def lo : Phase → ℤ
  | .entry => Le t
  | _ => Lm t

def hi : Phase → ℤ
  | .exit => Ue t
  | _ => Um t

def Accepted (p : Phase) (b : State m A) :=
  lo t p ≤ low t b ∧ 0 ≤ J t b ∧ high t b ≤ hi t p

structure Gaps where
  left : ℝ
  right : ℝ
  top : ℝ

def Gaps.safe (g : Gaps) := 0 ≤ g.left ∧ 0 ≤ g.right ∧ 0 ≤ g.top
def Gaps.strict (g : Gaps) := 0 < g.left ∧ 0 < g.right ∧ 0 < g.top
def Gaps.large (g : Gaps) := 1/8 ≤ g.left ∧ 1/8 ≤ g.right ∧ 1/8 ≤ g.top
def Gaps.tracks (s g : Gaps) := Reads s.left g.left ∧ Reads s.right g.right ∧ Reads s.top g.top

def ideal (p : Phase) (b : State m A) : Gaps :=
  ⟨fraction (low t b-lo t p) 8, fraction (J t b) (20*H t),fraction (hi t p-high t b) 8⟩

variable {t}
theorem margins (h : Bounds t) (p : Phase) (b : State m A) :
    Gap (low t b-lo t p) 8 ∧ Gap (J t b) (20*H t) ∧ Gap (hi t p-high t b) 8 := by
  obtain ⟨l,e,u,v,j⟩ := binary_margins h b
  cases p
  · exact ⟨l,j,u⟩
  · exact ⟨e,j,u⟩
  · exact ⟨l,j,v⟩

theorem test (h : Bounds t) {p : Phase} {b : State m A} {g : Gaps}
    (r : (ideal t p b).tracks g) :
    (g.safe ↔ Accepted t p b) ∧ (g.strict ↔ Accepted t p b) := by
  obtain ⟨l,j,u⟩ := margins h p b
  obtain ⟨a,x⟩ := Reads.sign l r.1
  obtain ⟨d,y⟩ := Reads.sign j r.2.1
  obtain ⟨e,z⟩ := Reads.sign u r.2.2
  simp only [Gaps.safe,Gaps.strict,Accepted,a,d,e,x,y,z,sub_nonneg,and_self]

theorem large (h : Bounds t) {p : Phase} {b : State m A} (ok : Accepted t p b) :
    (ideal t p b).large := by
  obtain ⟨l,j,u⟩ := margins h p b
  exact ⟨lower l (sub_nonneg.mpr ok.1), lower j ok.2.1, lower u (sub_nonneg.mpr ok.2.2)⟩

def mix (s x y : ℝ) := (1-s)*x+s*y
def Gaps.between (x y : Gaps) (s : ℝ) : Gaps :=
  ⟨mix s x.left y.left,mix s x.right y.right,mix s x.top y.top⟩

theorem flip_strict (h : Bounds t) {x y : State m A} (edit : Edit t x y)
    {s : ℝ} (l : 0 ≤ s) (r : s ≤ 1) {a : Gaps}
    (g : ((ideal t .ordinary x).between (ideal t .ordinary y) s).tracks a) :
    a.strict := by
  have high {u v : ℝ} (h1 : 1/8 ≤ u) (h2 : 1/8 ≤ v) : 1/8 ≤ mix s u v := by
    unfold mix
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr r),mul_le_mul_of_nonneg_left h2 l]
  obtain ⟨x1,x2,x3⟩ := large h (p:=.ordinary) edit.1
  obtain ⟨y1,y2,y3⟩ := large h (p:=.ordinary) edit.2.1
  exact ⟨g.1.positive (high x1 y1),g.2.1.positive (high x2 y2),g.2.2.positive (high x3 y3)⟩

theorem exit_upper (h : Bounds t) {b : State m A} (ok : Ordinary t b)
    {g : ℝ} (r : Reads (ideal t .exit b).top g) (safe : 0 ≤ g) : Exit t b := by
  have z := ((Reads.sign (margins h .exit b).2.2 r).1).mp safe
  exact ⟨ok.1,ok.2.1,sub_nonneg.mp z⟩

end
end Bloom.Reading
