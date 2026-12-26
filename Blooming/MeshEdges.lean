import Blooming.MeshOuter

namespace Bloom.Mesh.Frame
noncomputable section
variable {n : Nat} (f : Frame n) {a κ t : ℝ}

structure Point where
  r : ℝ
  d : ℝ
  h : ℝ

def mix (t x y : ℝ) := x+t*(y-x)
def segment (x y : Point) (t : ℝ) : Point :=
  ⟨mix t x.r y.r, mix t x.d y.d, mix t x.h y.h⟩

inductive Plane (n : Nat)
  | side | endPlane | data (k : Fin (n+1))

def slack (a κ : ℝ) (x : Point) : Plane n → ℝ
  | .side => x.d + a*x.h
  | .endPlane => f.guard κ x.r x.d - x.h
  | .data k => f.height k.val x.r x.d - x.h

theorem blend_height (x y : Point) (t : ℝ) (k : Nat) :
    f.height k (mix t x.r y.r) (mix t x.d y.d) =
    mix t (f.height k x.r x.d) (f.height k y.r y.d) := by
  unfold height mix
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    simp only [sumTo]
    rw [ih]
    split
    · next h =>
      have e := f.D_affine ⟨k,h⟩ x.r y.r t
      dsimp only at e
      rw [e];ring
    · ring

theorem blend_slack (x y : Point) (t : ℝ) (g : Plane n) :
    f.slack a κ (segment x y t) g = mix t (f.slack a κ x g) (f.slack a κ y g) := by
  cases g with
  | side => simp only [slack,segment,mix];ring
  | endPlane =>
    simp only [slack,guard,segment,f.blend_height]
    unfold mix
    ring
  | data k =>
    simp only [slack,segment,f.blend_height]
    unfold mix
    ring

def corner (a κ : ℝ) (i : Fin n) (side : Bool) : Point :=
  let r := if side then f.left a i else f.right κ i
  ⟨r,f.D r i,f.ridge i r⟩

def vertexOn (i : Fin n) (side : Bool) : Plane n → Prop
  | .side => side = true
  | .endPlane => side = false
  | .data k => k.val = i.val ∨ k.val = i.val+1

def edgeOn (i : Fin n) (side : Bool) : Plane n → Prop
  | .side => side = true
  | .endPlane => side = false
  | .data k => k.val = i.val+1

namespace Small
variable {f : Frame n} (s : f.Small a κ)
include s

theorem vertex (i : Fin n) (side : Bool) (g : Plane n) :
    0 ≤ f.slack a κ (f.corner a κ i side) g ∧
    (f.slack a κ (f.corner a κ i side) g = 0 ↔ vertexOn i side g) := by
  let r := if side then f.left a i else f.right κ i
  have u : f.left a i < f.right κ i := by linarith only [s.span i]
  have l : f.left a i ≤ r := by unfold r; split <;> first | exact le_rfl | exact u.le
  have v : r ≤ f.right κ i := by unfold r; split <;> first | exact le_rfl | exact u.le
  obtain ⟨p,e,m⟩ := (s.clipped i).mpr ⟨l,v,rfl,rfl⟩
  obtain ⟨c,w,h⟩ := s.incidence i p e m
  cases g with
  | side =>
    refine ⟨p.side,c.trans ?_⟩
    cases side <;> simp [vertexOn,r,u.ne']
  | endPlane =>
    refine ⟨sub_nonneg.mpr p.endPlane,sub_eq_zero.trans (eq_comm.trans (w.trans ?_))⟩
    cases side <;> simp [vertexOn,r,u.ne]
  | data k =>
    exact ⟨sub_nonneg.mpr (p.data k.val (Nat.le_of_lt_succ k.isLt)),
      sub_eq_zero.trans (eq_comm.trans (h k.val (Nat.le_of_lt_succ k.isLt)))⟩

theorem distinct (i j : Fin n) (v : i < j) (side : Bool) :
    (f.corner a κ i side).r ≠ (f.corner a κ j side).r := by
  cases side
  · exact (s.right_order i j v).ne'
  · exact (s.left_order i j v).ne

omit s in
private theorem middle {x y : ℝ} (l : 0 < t) (u : t < 1) (p : 0 ≤ x) (q : 0 ≤ y) :
    0 ≤ mix t x y ∧ (mix t x y = 0 ↔ x = 0 ∧ y = 0) := by
  rw [show mix t x y = (1-t)*x+t*y by unfold mix;ring]
  have a := sub_pos.mpr u
  have b := mul_nonneg a.le p
  have c := mul_nonneg l.le q
  refine ⟨add_nonneg b c,?_⟩
  constructor
  · intro h
    exact ⟨(mul_eq_zero.mp (show (1-t)*x = 0 by linarith only [h,b,c])).resolve_left a.ne',
      (mul_eq_zero.mp (show t*y = 0 by linarith only [h,b,c])).resolve_left l.ne'⟩
  · rintro ⟨rfl,rfl⟩;ring

theorem edge (i j : Fin n) (v : i.val+1 = j.val) (side : Bool)
    (l : 0 < t) (u : t < 1) (g : Plane n) :
    let z := segment (f.corner a κ i side) (f.corner a κ j side) t
    0 ≤ f.slack a κ z g ∧
    (f.slack a κ z g = 0 ↔ edgeOn i side g) := by
  intro z
  have m := s.vertex i side g
  have r := s.vertex j side g
  have w := middle l u m.1 r.1
  unfold z
  rw [f.blend_slack,w.2,m.2,r.2]
  refine ⟨w.1,?_⟩
  cases g with
  | side => simp [vertexOn,edgeOn]
  | endPlane => simp [vertexOn,edgeOn]
  | data k =>
    unfold vertexOn edgeOn
    omega
end Small
end
end Bloom.Mesh.Frame
