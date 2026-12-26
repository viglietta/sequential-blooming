import Blooming.AngularSmallMixLimit

namespace Bloom.Plan.EmitPlane.Instrument.Blend
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {c : ℚ} {v : Fixed} {p : Nat} {y z : ℚ}
open Realize Filter Topology Spatial Target
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {w : Tangent.Point}
    {k : α → Nat} {ξ : α → ℚ} {input : α → Fixed} {α₀ : α → ℚ}

open Compact (selector)

theorem cap_budget (v : Fixed) :
    let d := register v
    let i := (selector v.G v.a v.b).val
    let b : ℝ := MachineGraph.scaleBudget d
    |9/10 * (Logic.M d:ℝ)*i + d.T - 1/8| ≤ b ∧
    |((i:ℝ)+1)*spacing v*(Logic.M d:ℝ) - 1/20*Logic.M d| ≤ b := by
  let d := register v
  let i := Pattern.slotNum d .z
  have m := M_pos v
  have q := Scale.reserve d
  have t : (d.T:ℝ) ≤ Logic.K d := by exact_mod_cast (graph v).bounded
  have x : (i.val:ℝ) ≤ Logic.N d := by exact_mod_cast i.isLt.le
  have w := mul_le_mul_of_nonneg_left x m.le
  have low := mul_nonneg m.le (Nat.cast_nonneg (α:=ℝ) i.val)
  have z := rise_limits ⟨v,i⟩
  simp only [rise,Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] at z
  have a := mul_nonneg z.1 m.le
  have u := mul_le_mul_of_nonneg_right z.2 m.le
  have n := (Scale.ranges d).2.2.1
  have p := Nat.cast_nonneg (α:=ℝ) d.T
  change |9/10 * (Logic.M d:ℝ)*i.val + d.T - 1/8| ≤ _ ∧
    |((i.val:ℝ)+1)*spacing v*(Logic.M d:ℝ) - 1/20*Logic.M d| ≤ _
  unfold d at *
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [m,q,t,w,low,a,u,n,p]

theorem cap_step (pos : 0 < c) (lim : c ≤ 1/4096) (v : Fixed) :
    |(lowCap c v:ℝ)| ≤ step c v ∧ |(highCap c v:ℝ)| ≤ step c v := by
  let d := register v
  have h := small pos (lim.trans (by norm_num)) v
  have b : (step c v:ℝ)^4 * MachineGraph.scaleBudget d ≤ step c v := by
    have k : (step c v:ℝ)^3 ≤ step c v := by
      simpa using pow_le_pow_of_le_one h.pos.le (h.tiny.trans h.unit) (by decide : 1 ≤ 3)
    have u := mul_le_mul_of_nonneg_right (h.Bt.trans h.unit) (pow_nonneg h.pos.le 3)
    unfold d
    linarith only [k,u]
  unfold lowCap highCap
  push_cast
  rw [abs_mul,abs_mul (_ ^ 4),abs_of_pos (pow_pos h.pos 4)]
  exact ⟨(mul_le_mul_of_nonneg_left (cap_budget v).1 (pow_nonneg h.pos.le 4)).trans b,
    (mul_le_mul_of_nonneg_left (cap_budget v).2 (pow_nonneg h.pos.le 4)).trans b⟩

theorem caps (pos : ∀ᶠ i in ℱ, 0 < α₀ i ∧ α₀ i ≤ 1/4096)
    (q : Tendsto (fun i => (step (α₀ i) (input i):ℝ)) ℱ (𝓝 0)) :
    Tendsto (fun i => (lowCap (α₀ i) (input i):ℝ)) ℱ (𝓝 0) ∧
    Tendsto (fun i => (highCap (α₀ i) (input i):ℝ)) ℱ (𝓝 0) := by
  have j := pos.mono fun i t => cap_step t.1 t.2 (input i)
  have a : Tendsto (fun i => -(step (α₀ i) (input i):ℝ)) ℱ (𝓝 0) := by simpa using q.neg
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' a q
      (j.mono fun _ h => (abs_le.mp h.1).1) (j.mono fun _ h => (abs_le.mp h.1).2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' a q
      (j.mono fun _ h => (abs_le.mp h.2).1) (j.mono fun _ h => (abs_le.mp h.2).2)⟩

end
end Bloom.Plan.EmitPlane.Instrument.Blend
