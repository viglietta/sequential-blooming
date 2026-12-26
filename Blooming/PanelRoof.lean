import Blooming.PanelContact
import Blooming.MeshFrame

namespace Bloom.Mesh.Frame
open Spatial
noncomputable section
variable {n : Nat} (f : Frame n)

def nextSheet (f : Frame n) (i : Fin n) (u : Sheet) : Sheet :=
  ⟨u.a - f.β i * f.slope i, u.b + f.β i, u.h + f.β i * f.start i * f.slope i⟩

def roof : Nat → Sheet
  | 0 => ⟨0,0,0⟩
  | k+1 => if h : k < n then f.nextSheet ⟨k,h⟩ (roof k) else roof k

theorem roof_step (i : Fin n) :
    f.roof (i.val+1) = f.nextSheet i (f.roof i.val) := by rw [roof,dite_eq_left i.isLt]

theorem roof_at (k : Nat) (x : V) : (f.roof k).atP x = f.height k x.1 x.2.1 := by
  induction k with
  | zero => simp [roof,height,sumTo,Sheet.atP]
  | succ k ih =>
    unfold height at ih ⊢
    rw [roof,sumTo]
    split
    next h =>
      rw [← ih,f.line]
      simp only [nextSheet,Sheet.atP]
      ring
    rw [add_zero,ih]

theorem cost_step (i : Fin n) :
    |(f.roof i.val).a - (f.roof (i.val+1)).a| +
      |(f.roof i.val).b - (f.roof (i.val+1)).b| ≤ 2 * f.β i := by
  rw [f.roof_step]
  have e := f.inc i
  have a : 0 < f.slope i := by linarith
  have b := f.pos i
  simp only [nextSheet,sub_sub_cancel,sub_add_cancel_left,abs_neg,abs_of_pos b,
    abs_of_pos (mul_pos b a)]
  linarith only [mul_le_of_le_one_right b.le (show f.slope i ≤ 1 by linarith)]

theorem roof_cost (k : Nat) (h : k ≤ n) :
    (f.roof k).slope ≤ 2 * sumTo f.β k := by
  induction k with
  | zero => simp [roof,Sheet.slope,sumTo]
  | succ k ih =>
    let i : Fin n := ⟨k,h⟩
    have a := f.cost_step i
    have b := ih (by omega)
    have step : sumTo f.β (k+1) = sumTo f.β k + f.β i := increment f.β i
    rw [step]
    unfold Sheet.slope at b ⊢
    have tri (p q : ℝ) : |q| ≤ |p-q| + |p| := by
      simpa only [sub_zero,abs_sub_comm q p] using abs_sub_le q p 0
    change |(f.roof k).a - (f.roof (k+1)).a| +
      |(f.roof k).b - (f.roof (k+1)).b| ≤ _ at a
    linarith only [a,b,tri (f.roof k).a (f.roof (k+1)).a,tri (f.roof k).b (f.roof (k+1)).b]

theorem step_gap (i : Fin n) (x : V) :
    (f.roof (i.val+1)).atP x = (f.roof i.val).atP x +
      f.β i * (x.2.1 - f.D x.1 i) := by
  rw [roof_at,roof_at]
  exact increment (fun j => f.β j * (x.2.1 - f.D x.1 j)) i

end
end Bloom.Mesh.Frame
