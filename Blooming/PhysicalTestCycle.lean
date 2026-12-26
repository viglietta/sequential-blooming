import Blooming.Obstruction
import Blooming.CornerCone

namespace Bloom.PhysicalTest
noncomputable section
open Spatial

section Scalars
variable {α : Type} {f g : α → ℝ} {a b c : α}

def Rise (f g : α → ℝ) (a b : α) := f b*g a < f a*g b

theorem chain (ha : 0 < f a) (hb : 0 ≤ f b) (hc : 0 ≤ f c)
    (ab : Rise f g a b) (bc : Rise f g b c) : Rise f g a c := by
  unfold Rise at *
  have m : 0 < f b := by
    by_contra bad
    have e : f b = 0 := le_antisymm (le_of_not_gt bad) hb
    rw [e,zero_mul] at ab
    rw [e,zero_mul] at bc
    have h : 0 < g b := pos_of_mul_pos_right ab ha.le
    exact bc.not_ge (mul_nonneg hc h.le)
  apply (mul_lt_mul_iff_of_pos_left m).mp
  linarith only [mul_le_mul_of_nonneg_left ab.le hc,mul_lt_mul_of_pos_left bc ha]

def Arc (f g : α → ℝ) (x y : α) :=
  0 ≤ f x ∧ 0 ≤ f y ∧ Rise f g x y

def Path (f g : α → ℝ) (x y : α) (xs : List α) :=
  ∀ e ∈ (x::xs).zip (xs ++ [y]), Arc f g e.1 e.2

theorem incoming {xs : List α} (h : Path f g a b xs) : ∃ x, Arc f g x b := by
  induction xs generalizing a with
  | nil => exact ⟨a,h (a,b) List.mem_cons_self⟩
  | cons y ys ih => exact ih (a:=y) (fun e m => h e (List.mem_cons_of_mem _ m))

theorem walk {xs : List α} (h : Path f g b c xs) (ha : 0 < f a)
    (ab : Rise f g a b) : Rise f g a c := by
  induction xs generalizing b with
  | nil =>
    obtain ⟨u,v,w⟩ := h (b,c) List.mem_cons_self
    exact chain ha u v ab w
  | cons y ys ih =>
    obtain ⟨u,v,w⟩ := h (b,y) List.mem_cons_self
    exact ih (b:=y) (fun e m => h e (List.mem_cons_of_mem _ m)) (chain ha u v ab w)

theorem no_cycle {xs : List α} (h : Path f g a a (b::xs)) : False := by
  obtain ⟨p,q,u⟩ := h (a,b) List.mem_cons_self
  obtain ⟨w,l,_,v⟩ := incoming h
  have z : 0 < f a := by
    by_contra bad
    have e := le_antisymm (le_of_not_gt bad) p
    unfold Rise at u v
    rw [e,zero_mul] at u v
    have j : 0 < g a := pos_of_mul_pos_right v l
    exact u.not_ge (mul_nonneg q j.le)
  exact (lt_irrefl _ (walk (xs:=xs) (c:=a)
    (fun e m => h e (List.mem_cons_of_mem _ m)) z u))

end Scalars

def area (n a b : V) := dot n (cross a b)

theorem side (n x y z : V) :
    dot (cross n (y-x)) (z-x) = area n (z-x) (z-y) := by
  simp only [area,dot,cross,Prod.fst_sub,Prod.snd_sub];ring

theorem ratio {n a b w u : V} (ha : dot n a = 0) (hb : dot n b = 0)
    (hw : dot n w = 0) (v : 0 < dot u w) (h : 0 < area n a b) :
    dot u b * area n w a < dot u a * area n w b := by
  have y := Corner.det n a b a b w
  rw [ha,hb,hw,zero_mul,zero_mul,zero_mul] at y
  have g : dot a (cross b w) = 0 := (mul_eq_zero.mp (y.trans (by ring))).resolve_left h.ne'
  have id : dot u w * area n a b =
      dot u a*area n w b - dot u b*area n w a + dot n u*dot a (cross b w) := by
    simp only [area,dot,cross];ring
  rw [g,mul_zero,add_zero] at id
  exact sub_pos.mp (id ▸ mul_pos v h)

end
end Bloom.PhysicalTest
