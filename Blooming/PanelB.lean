import Blooming.PanelBMotion

namespace Bloom.Cert.Ref.PanelB
open Spatial
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable (x : Param → ℝ)

def g (v : Spatial.V) := Spatial.dot (P x Tangent.L) v -
  E x Tangent.m * Spatial.dot (P x F) v -
  (Spatial.dot (P x Tangent.L) (P x Tangent.baseB) -
    E x Tangent.m * Spatial.dot (P x F) (P x Tangent.baseB))

def q (v : Spatial.V) := Spatial.dot (P x Tangent.Y) v

theorem limiting : g x (P x Tangent.tip) = E x Tangent.g ∧
    q x (P x Tangent.tip) = E x Tangent.q := ⟨rfl,rfl⟩

theorem direction : P x F = (-2/Real.sqrt 229,0,15/Real.sqrt 229) := by
  simp only [F,unit,d0,mk,neg,nu x 2,nu x 0,nu x 15]
  norm_num [Spatial.sq,Spatial.dot]
  constructor <;> ring

theorem normal : P x Tangent.L = (15/Real.sqrt 229,0,2/Real.sqrt 229) := by
  rw [Tangent.L,cross,Y,direction]
  norm_num [Spatial.cross]
  ring

theorem tip :
    P x Tangent.endpoint = (396+Real.sqrt 5*100,0,1230) := by
  have h : P x (node 1) = (200-2*100,100,-1000) := by
    simp only [node,old,mk,neg,nu x 0,nu x 100,nu x 1000];norm_num
  have e := endpoint x
  rw [effect x h,origin] at e
  rw [eq_sub_iff_add_eq.mpr e.symm]
  norm_num
  ring

theorem slope : E x Tangent.m = (60 - 15*Real.sqrt 5)/(450+2*Real.sqrt 5) := by
  rw [Tangent.m,div,dot,dot,minus,normal,direction,base,tip]
  simp only [Spatial.dot,Prod.fst_sub,Prod.snd_sub]
  have d : (0:ℝ) < 450+2*Real.sqrt 5 := by positivity
  have b : (0:ℝ) < 200*Real.sqrt 5 + 45000 := by positivity
  field_simp
  ring_nf
  have g : (45000+Real.sqrt 5*200) ≠ 0 := by positivity
  field_simp
  ring

theorem read {k : Nat} {y z : ℝ} (e : P x (node k) = (200-2*y,y,z)) :
    q x (translated x k) = 0 ∧
    g x (translated x k) =
      229 * Real.sqrt 5 * (30*y+z-2000) / ((450+2*Real.sqrt 5)*Real.sqrt 229) := by
  rw [q,g,Y,normal,direction,base,slope,translated,effect x e,origin]
  norm_num [Spatial.dot]
  field_simp
  ring

theorem coords {k : Nat} (c : k ∈ cycle .B) :
    ∃ y z : ℝ, P x (node k) = (200-2*y,y,z) ∧
      2000 ≤ 30*y+z ∧ (30*y+z=2000 ↔ k=0 ∨ k=1) := by
  simp [cycle] at c
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨0,2000,?_⟩
    rw [first];norm_num
  · refine ⟨100,-1000,?_⟩
    simp only [node,old,mk,neg,nu x 0,nu x 100,nu x 1000];norm_num
  · refine ⟨100,0,?_⟩
    rw [extra];norm_num
  · refine ⟨100,1000,?_⟩
    simp only [node,old,mk,nu x 0,nu x 100,nu x 1000];norm_num
  · refine ⟨90,1200,?_⟩
    simp only [node,old,mk,nu x 20,nu x 90,nu x 1200];norm_num
  · refine ⟨0,2200,?_⟩
    simp only [node,old,mk,nu x 200,nu x 0,nu x 2200];norm_num

theorem support {k : Nat} (c : k ∈ cycle .B) :
    q x (translated x k) = 0 ∧ 0 ≤ g x (translated x k) ∧
    (g x (translated x k) = 0 ↔ k = 0 ∨ k = 1) := by
  obtain ⟨y,z,e,h,i⟩ := coords x c
  obtain ⟨a,b⟩ := read x e
  rw [b]
  have l : 0 ≤ 30*y+z-2000 := sub_nonneg.mpr h
  refine ⟨a,by positivity,?_⟩
  rw [div_eq_zero_iff,or_iff_left (by positivity),mul_eq_zero,
    or_iff_right (by positivity),sub_eq_zero]
  exact i

theorem deployed_support {k : Nat} (c : k ∈ cycle .B) :
    let d := vec (Expr.point realRoot x (Sweep.turn .B (some 1) ⟨node k,some k⟩).point) -
      vec (Expr.point realRoot x O)
    q x d = 0 ∧ 0 ≤ g x d ∧ (g x d = 0 ↔ k = 0 ∨ k = 1) :=
  support x c
end
end Bloom.Cert.Ref.PanelB
