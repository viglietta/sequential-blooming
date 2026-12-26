import Blooming.EmitPlaneMixed
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {d : Data} {s : Table} (b : Laws d s) (L : List Key)
include b
set_option maxHeartbeats 1000000

theorem two : Allow L (first d s L) (some .P) (normal d s L (some .P)) := by
  intro f z
  have lp := sub_pos.mpr (b.order.trans b.r)
  have e (h : none ∈ L) : f (s none) = 0 := z _ h (by decide)
  have c (h : some .C ∈ L) : f (s (some .C)) = 0 := z (some .C) h (by decide)
  change Same (f (s (some .P))) _
  unfold normal
  rw [pick]
  by_cases h : none ∈ L
  · rw [ite_eq_left h]
    by_cases j : some .C ∈ L
    · rw [ite_eq_left j]
      refine ⟨d.η*d.p*(1-d.p),mul_pos (mul_pos b.η b.p) lp,?_⟩
      simp [modified,b.P,mix,e h,c j]
    rw [ite_eq_right j]
    refine ⟨d.p,b.p,?_⟩
    simp [modified,b.P,mix,e h]
    ring
  rw [ite_eq_right h]
  by_cases j : some .C ∈ L
  · rw [ite_eq_left j]
    refine ⟨1-d.p,lp,?_⟩
    simp [modified,b.P,mix,c j]
    ring
  rw [ite_eq_right j]
  exact same _

theorem three : Allow L (second d s L) (some .V) (normal d s L (some .V)) := by
  intro f z
  change Same (f (s (some .V))) _
  unfold normal
  rw [pick]
  by_cases h : some .C ∈ L
  · rw [ite_eq_left h]
    obtain ⟨y,k⟩ := b.V
    have e : f (s (some .C)) = 0 := z (some .C) h (by decide)
    by_cases j : some .Q ∈ L
    · rw [ite_eq_left j]
      have q : f (s (some .Q)) = 0 := z (some .Q) j (by decide)
      refine ⟨d.τ,b.τ,?_⟩
      simp [modified,k,e,q]
    rw [ite_eq_right j]
    by_cases l : some .guard ∈ L
    · rw [ite_eq_left l]
      have w : f (s (some .guard)) = 0 := z (some .guard) l (by decide)
      refine ⟨d.κ,b.κ,?_⟩
      simp [modified,k,e,b.W] at w ⊢
      have nz := b.κ.ne'
      field_simp
      linear_combination d.a*w
    rw [ite_eq_right l]
    exact same _
  rw [ite_eq_right h]
  exact same _

theorem four : Allow L (third d s L) (some .guard) (normal d s L (some .guard)) := by
  intro f z
  change Same (f (s (some .guard))) _
  unfold normal
  rw [pick]
  by_cases h : some .Q ∈ L
  · rw [ite_eq_left h]
    have q : f (s (some .Q)) = 0 := z (some .Q) h (by decide)
    refine ⟨d.κ,b.κ,?_⟩
    simp [modified,b.W,q]
  rw [ite_eq_right h]
  exact same _

theorem five : Allow L (fourth d s L) (some .G) (normal d s L (some .G)) := by
  intro f z
  change Same (f (s (some .G))) _
  unfold normal
  rw [pick]
  by_cases h : some .A ∈ L
  · rw [ite_eq_left h]
    have q : f (s (some .A)) = 0 := z (some .A) h (by decide)
    refine ⟨d.η,b.η,?_⟩
    simp [modified,b.G,q]
  rw [ite_eq_right h]
  by_cases h : some .E ∈ L
  · rw [ite_eq_left h]
    have q : f (s (some .E)) = 0 := z (some .E) h (by decide)
    refine ⟨d.η,b.η,?_⟩
    simp [modified,b.G,b.E] at q ⊢
    linear_combination q
  rw [ite_eq_right h]
  exact same _

theorem six : Allow L (fifth d s L) (some .E) (normal d s L (some .E)) := by
  intro f z
  change Same (f (s (some .E))) _
  unfold normal
  rw [pick]
  by_cases h : some .A ∈ L
  · rw [ite_eq_left h]
    have q : f (s (some .A)) = 0 := z (some .A) h (by decide)
    refine ⟨d.η,b.η,?_⟩
    simp [modified,b.E,q]
  rw [ite_eq_right h]
  exact same _

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
