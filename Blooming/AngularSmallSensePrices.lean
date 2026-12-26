import Blooming.AngularSmallSenseMiddle
import Blooming.AngularSmallSenseRates
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ}
open Cert.Ref.Axes (base10)

def fee (s : Cert.Ref.Axes.Slot) (p : Probe) (x : Hit) : ℝ :=
  (price x:ℝ) * (pointData p x s:ℝ)

set_option linter.unusedTactic false in
theorem prices (v : Fixed) (p : Probe) (i : Fin (size v)) :
    fee .a p ⟨v,i⟩ = left (register v) (atSite ⟨v,i⟩) ∧
    fee .c p ⟨v,i⟩ = top (register v) (atSite ⟨v,i⟩) ∧
    fee .b p ⟨v,i⟩ = middle (register v) (atSite ⟨v,i⟩) := by
  have r : rank (register v) (atSite ⟨v,i⟩) = (i.val:ℝ)+1 := rank_at i
  have ne := (M_pos v).ne'
  have eq : (M (register v):ℝ) = 5*fifth (register v) := by unfold M;push_cast;rfl
  unfold fee middle
  rw [r]
  simp only [price,pointData,rise,spacing,extraL,extraU,groupAt,valueAt]
  let t := register v
  suffices ∀ s : Site v,
      let g := group (d:=v) s
      let w := Plan.EmitPlane.Instrument.weight (d:=v) s
      let h := if g = .aux then w else (M t:ℚ)
      let a := if g = .aux then 0 else
        (w + (if feeX (d:=v) s then 1/4 else 0)) * (M t:ℚ)⁻¹
      let b := if g = .aux then 0 else
        (w - (if feeY (d:=v) s then 1/4 else 0)) * (M t:ℚ)⁻¹
      (h:ℝ) * ((((base10 g .a:ℚ)/10 + a:ℚ)):ℝ) = left t s ∧
      (h:ℝ) * ((((base10 g .c:ℚ)/10 + b:ℚ)):ℝ) = top t s ∧
      (h:ℝ) * ((((base10 g .b:ℚ)/10 + (Logic.H t:ℚ)⁻¹ * (i.val+1):ℚ)):ℝ) =
        offset t s + (Logic.H t:ℝ)⁻¹ * ((i.val + 1) * loadM t s) from
    this (atSite ⟨v,i⟩)
  intro s
  unfold t
  have f : (register v).first = Compact.first v.m := rfl
  have g : (register v).second = Compact.second v.m := rfl
  cases s <;>
    norm_num [group,base10,Plan.EmitPlane.Instrument.weight,feeX,feeY,loadM,offset,top,left,f,g]
  all_goals
    repeat' apply And.intro
    all_goals first | ring1 | (field_simp [ne]; all_goals rw [eq])
    all_goals first | ring1 | (split <;> norm_num <;> ring)
end
end Bloom.Angular.Sense
