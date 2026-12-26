import Blooming.RealizeVariation

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

open Cert.Ref.Panel (U)

namespace Box
def positiveCone (u a b c x y z : V) :=
  0 < dot a (cross b c) ∧
  0 < dot u (cross b c) ∧ 0 < dot u (cross c a) ∧ 0 < dot u (cross a b) ∧
  0 < 5000 * dot a (cross b c) - (dot u (cross b c) * dot a x +
    dot u (cross c a) * dot b y + dot u (cross a b) * dot c z)

theorem upper {u a b c x y z : V} (p : positiveCone u a b c x y z) {t : V}
    (l : dot a t ≤ dot a x) (m : dot b t ≤ dot b y) (s : dot c t ≤ dot c z) :
    dot u t < 5000 := by
  have e : dot u t * dot a (cross b c) = dot u (cross b c) * dot a t +
      dot u (cross c a) * dot b t + dot u (cross a b) * dot c t := by
    simp only [dot,cross];ring
  obtain ⟨q,d,f,g,r⟩ := p
  apply lt_of_mul_lt_mul_right _ q.le
  rw [e]
  exact lt_of_le_of_lt (add_le_add (add_le_add (mul_le_mul_of_nonneg_left l d.le)
    (mul_le_mul_of_nonneg_left m f.le)) (mul_le_mul_of_nonneg_left s g.le)) (sub_pos.mp r)

theorem continuity {u a b c x y z : V} {A B C X Y Z : α → V}
    (p : positiveCone u a b c x y z)
    (ha : Tendsto A ℱ (𝓝 a)) (hb : Tendsto B ℱ (𝓝 b)) (hc : Tendsto C ℱ (𝓝 c))
    (hx : Tendsto X ℱ (𝓝 x)) (hy : Tendsto Y ℱ (𝓝 y)) (hz : Tendsto Z ℱ (𝓝 z)) :
    ∀ᶠ i in ℱ, positiveCone u (A i) (B i) (C i) (X i) (Y i) (Z i) := by
  have h₀ := tend_dot ha (tend_cross hb hc)
  have h : Tendsto (fun _ : α => u) ℱ (𝓝 u) := tendsto_const_nhds
  have h₁ := tend_dot h (tend_cross hb hc)
  have h₂ := tend_dot h (tend_cross hc ha)
  have h₃ := tend_dot h (tend_cross ha hb)
  have h₄ := (h₀.const_mul 5000).sub (((h₁.mul (tend_dot ha hx)).add
    (h₂.mul (tend_dot hb hy))).add (h₃.mul (tend_dot hc hz)))
  obtain ⟨q,l,m,r,t⟩ := p
  filter_upwards [h₀.eventually (lt_mem_nhds q),h₁.eventually (lt_mem_nhds l),
    h₂.eventually (lt_mem_nhds m),h₃.eventually (lt_mem_nhds r),h₄.eventually (lt_mem_nhds t)]
    with i p0 p1 p2 p3 p4
  exact ⟨p0,p1,p2,p3,p4⟩

def limiting (v : Point) (u : V) (fa fb fc : Face) :=
  positiveCone u (U v fa) (U v fb) (U v fc)
    (relative v (i₀ fa)) (relative v (i₀ fb)) (relative v (i₀ fc))

theorem direction (corn : Corners ℱ F v) (box : Cert.Brackets bounds v)
    {u : V} {fa fb fc : Face} (ha : main fa) (hb : main fb) (hc : main fc)
    (p : limiting v u fa fb fc) :
    ∀ᶠ i in ℱ, ∀ t, (F i).body.contains t → dot u t < 5000 := by
  have aux (D : Data) (t : V) (h : D.body.contains t) (f : Face) (m : main f) :
      dot (D.plane (flag f)) t ≤ dot (D.plane (flag f)) (D.node (i₀ f)) := by
    have e : dot (D.plane (flag f)) (D.node (i₀ f)) = D.body.offset (D.number (flag f)) :=
      (support D (selected m).1.2.2).2
    rw [e]
    exact h _
  filter_upwards [continuity p (corn.normal box ha) (corn.normal box hb) (corn.normal box hc)
      (corn _ (selected ha).1.1) (corn _ (selected hb).1.1) (corn _ (selected hc).1.1)]
    with i g t ok
  exact upper g (aux (F i) _ ok _ ha) (aux (F i) _ ok _ hb) (aux (F i) _ ok _ hc)

end Box
end
end Bloom.Realize
