import Blooming.RealizeBoxCheck

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

open Cert.Ref.Panel (U)

theorem box_bound (t : V)
    (l : t.1 + t.2.2 < 5000) (r : -t.1 + t.2.2 < 5000)
    (u : t.2.1 + t.2.2 < 5000) (d : -t.2.1 + t.2.2 < 5000) (z : -t.2.2 < 5000) :
    mag t ≤ 15000 := by
  have h : t.2.2 ≤ 5000 := by linarith only [l,r]
  have x : t.1 ^ 2 ≤ 10000^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 10000-t.1 by linarith only [l,z])
      (show 0 ≤ 10000+t.1 by linarith only [r,z])]
  have y : t.2.1 ^ 2 ≤ 10000^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 10000-t.2.1 by linarith only [u,z])
      (show 0 ≤ 10000+t.2.1 by linarith only [d,z])]
  have w : t.2.2 ^ 2 ≤ 5000^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5000+t.2.2 by linarith only [z])]
  have q := mag_sq t
  simp only [Spatial.sq,dot] at q
  nlinarith only [x,y,w,q]

theorem Corners.bounded (corn : Corners ℱ F v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ t, (F i).body.contains t → mag t ≤ 15000 := by
  obtain ⟨p,q,r,s,u⟩ := Box.verified
  have h (a : Pt) (e : Box.check a .D .d .H = true) :
      ∀ᶠ i in ℱ, ∀ t, (F i).body.contains t → dot (pt v a) t < 5000 :=
    Box.direction corn box (by decide) (by decide) (by decide) (Box.sound box e)
  have h' := Box.direction corn box (by decide) (by decide) (by decide) (Box.sound box u)
  filter_upwards [h _ p,h _ q,h _ r,h _ s,h'] with i h₁ h₂ h₃ h₄ h₅ t g
  have b := And.intro (h₁ t g) (And.intro (h₂ t g) (And.intro (h₃ t g) (And.intro (h₄ t g) (h₅ t g))))
  norm_num [dot,pt,vec,Cert.Expr.point,Cert.Expr.eval] at b
  obtain ⟨l,r₁,u₁,d,z⟩ := b
  apply box_bound <;> linarith only [l,r₁,u₁,d,z]

theorem Corners.tight (corn : Corners ℱ F v) (box : Cert.Brackets bounds v) :
    Tight ℱ F := ⟨15000,corn.bounded box⟩

theorem Legacy.uniform (h : Legacy ℱ F v) (box : Cert.Brackets bounds v)
    (ends : ∀ j ∈ [26,27,28,29], Tendsto (fun i => (F i).node j) ℱ (𝓝 (atCorner v j)))
    (split : Tendsto (fun i => (F i).plane (some .V)) ℱ (𝓝 (middle v)))
    (child : Tendsto (fun i => (F i).plane (some .Q)) ℱ (𝓝 (U v .c)))
    (flat : FlatTail ℱ F) : ∀ᶠ i in ℱ, Uniform (F i) :=
  (h.fan box ends split child ((h.corners.tight box).shrinks flat)).uniform box

end
end Bloom.Realize
