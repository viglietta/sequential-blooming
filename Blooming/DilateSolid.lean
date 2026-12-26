import Blooming.DilateBase

namespace Bloom.Dilate
open Spatial Target
noncomputable section
variable {n : Nat} (z : ℚ) (hz : 0 < z) (d : Solid n)

theorem dot_scale (r : ℝ) (x y : V) : dot x (r • y) = r * dot x y := by
  simp [dot]
  ring

def solid : Solid n where
  plane := d.plane
  offset i := (z:ℝ) * d.offset i
  tree := d.tree
  pin i := (z:ℝ) • d.pin i
  unit := d.unit
  adjacent := d.adjacent
  child i := by rw [dot_scale,d.child]
  parent i := by rw [dot_scale,d.parent]

theorem real_point (p : PointQ) : real (point z p) = (z:ℝ) • real p := by
  simp [real,point,Prod.smul_mk]

theorem represents (r : Search.Packet n) (a : Search.Represents r d) :
    Search.Represents (packet z r) (solid z d) := by
  refine ⟨a.tree,fun i => ?_,fun i => ?_⟩
  · change _ = (z:ℝ) • d.pin i
    rw [← a.pin]
    simp [packet, Search.fromPin, Prod.smul_mk]
  · obtain ⟨k,h,f,t⟩ := a.form i
    refine ⟨k,h,f,?_⟩
    change k * _ = (z:ℝ) * d.offset i
    rw [← t]
    simp [Search.fromOffset,packet]
    ring

include hz
theorem positive : (0:ℝ) < z := by exact_mod_cast hz

theorem onto (x : V) : ∃ y : V, x = (z:ℝ) • y :=
  ⟨(z:ℝ)⁻¹ • x, (smul_inv_smul₀ (positive z hz).ne' x).symm⟩

theorem cancel {x y : V} : (z:ℝ) • x = (z:ℝ) • y ↔ x = y := by
  refine ⟨fun e => ?_,congrArg _⟩
  have h := congrArg (fun v : V => (z:ℝ)⁻¹ • v) e
  simpa only [inv_smul_smul₀ (positive z hz).ne'] using h

theorem contains (x : V) : (solid z d).contains ((z:ℝ) • x) ↔ d.contains x := by
  simp only [Solid.contains,solid,dot_scale,mul_le_mul_iff_right₀ (positive z hz)]

theorem face (i : Fin (n+1)) (x : V) :
    (solid z d).onFace i ((z:ℝ) • x) ↔ d.onFace i x := by
  rw [Solid.onFace, Solid.onFace,contains z hz,dot_scale]
  exact and_congr_right fun _ => mul_right_inj' (positive z hz).ne'

theorem inside (i : Fin (n+1)) (x : V) :
    (solid z d).inside i ((z:ℝ) • x) ↔ d.inside i x := by
  rw [Solid.inside,Solid.inside,face z hz]
  simp only [solid,dot_scale,mul_lt_mul_iff_right₀ (positive z hz)]

theorem vertex (x : V) : (solid z d).vertex ((z:ℝ) • x) ↔ d.vertex x := by
  rw [Solid.vertex,Solid.vertex,contains z hz]
  apply and_congr_right
  intro _
  constructor
  · intro h y t a b e
    apply (cancel z hz).mp
    exact h _ _ ((contains z hz d _).mpr a) ((contains z hz d _).mpr b)
      (by rw [← smul_add,← smul_add,e])
  · intro h y t
    obtain ⟨y,rfl⟩ := onto z hz y
    obtain ⟨t,rfl⟩ := onto z hz t
    rw [contains z hz,contains z hz,← smul_add,← smul_add,cancel z hz,cancel z hz]
    exact h y t

theorem exactList (vs : List PointQ) (e : ∀ x, x ∈ vs.map real ↔ d.vertex x) :
    ∀ x, x ∈ (vs.map (point z)).map real ↔ (solid z d).vertex x := by
  intro x
  obtain ⟨x,rfl⟩ := onto z hz x
  rw [vertex z hz,← e,List.map_map,List.mem_map,List.mem_map]
  simp only [Function.comp_apply,real_point,cancel z hz]

theorem input (h : d.Input) : (solid z d).Input := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨x,a⟩ := h.volume
    exact ⟨(z:ℝ) • x,fun i => (dot_scale _ _ _).trans_lt
      (mul_lt_mul_of_pos_left (a i) (positive z hz))⟩
  · obtain ⟨r,a⟩ := h.bounded
    refine ⟨(z:ℝ)^2 * r,fun x => ?_⟩
    obtain ⟨x,rfl⟩ := onto z hz x
    rw [contains z hz]
    intro b
    have e : Spatial.sq ((z:ℝ) • x) = (z:ℝ)^2 * Spatial.sq x := by simp [Spatial.sq,dot]; ring
    exact e.trans_le (mul_le_mul_of_nonneg_left (a x b) (sq_nonneg _))
  · intro i
    obtain ⟨x,a⟩ := h.facets i
    exact ⟨_,(inside z hz d i x).mpr a⟩
  · obtain ⟨vs,a,r⟩ := h.vertices
    refine ⟨vs.map (fun x => (z:ℝ) • x),fun x => ?_,fun x hx => ?_⟩
    · obtain ⟨x,rfl⟩ := onto z hz x
      rw [vertex z hz,← a,List.mem_map]
      simp only [cancel z hz,exists_eq_right]
    · obtain ⟨y,h,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,v,w,rfl⟩ := r _ h
      exact ⟨_,_,_,(real_point z (u,v,w)).symm⟩
  · intro i
    obtain ⟨y,ne,a⟩ := h.hinges i
    refine ⟨(z:ℝ) • y,fun e => ne ((cancel z hz).mp e),fun x => ?_⟩
    obtain ⟨x,rfl⟩ := onto z hz x
    change ((z:ℝ) • x = (z:ℝ) • d.pin i ∨ _) → _
    rw [cancel z hz,cancel z hz,face z hz,face z hz]
    exact a x

end
end Bloom.Dilate
