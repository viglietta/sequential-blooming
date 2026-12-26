import Blooming.PanelSwivelRoll
import Blooming.AngularSmallSenseDelta
namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

open Angular.Sense (mark)
open Compact.Emit (register Fixed)
open Scale (nu eps)
variable {z : ℚ} {K : ℝ}

abbrev left (x : Sample) := joint x (P x) 0
abbrev right (x : Sample) := joint x (R x) (P x)
abbrev head (x : Sample) := joint x 1 (R x)
abbrev budget (z : ℚ) (K : ℝ) (x : Sample) := K * (τ z x.input)^6

structure Control (x : Sample) (z : ℚ) (K : ℝ) : Prop where
  order : Order x
  fine : Fine z (allowance z)
  large : 1 < speed x .P
  middle : 3/100 ≤ speed x .C ∧ speed x .C ≤ 1/20
  small : Angular.Sense.mark z x.input * 73 / 100000 ≤ speed x .R ∧ speed x .R ≤ Angular.Sense.mark z x.input / 1000
  pivots : mag (left x) + mag (right x) + mag (head x) ≤ budget z K x

theorem mark_travel (h : Fine z (allowance z)) (v : Compact.Emit.Fixed) :
    0 < Angular.Sense.mark z v ∧ Angular.Sense.mark z v ≤ travel z v := by
  have t : (Logic.M (register v):ℝ) ≤ cap v := by
    unfold cap
    linarith only [(Scale.ranges (register v)).2.2.2.2,Nat.cast_nonneg (α:=ℝ) (Logic.K (register v))]
  exact ⟨mul_pos (M_pos _) (rates h.pos _).positive,
    mul_le_mul_of_nonneg_right t (rates h.pos _).positive.le⟩

theorem small_range (h : Fine z (allowance z)) (v : Compact.Emit.Fixed) :
    travel z v ≤ 1/1000000 ∧ 100 * nu (cap v) (τ z v) ≤ 1/1000 := by
  have a := le_mul_of_one_le_left (h.travel_pos v).le h.large
  have b := le_mul_of_one_le_left ((h.travel_pos v).le.trans (h.travel_nu v)) h.large
  exact ⟨a.trans (h.travel_lt v),by linarith only [b,h.capped v]⟩

theorem Control.tiny (a : Control x z K) : 0 < speed x .R ∧ speed x .R ≤ 1/1000 := by
  have b := mark_travel a.fine x.input
  constructor <;> linarith only [a.small,b,(small_range a.fine x.input).1]

theorem control (g : Trend ℱ c X truth) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in ℱ, Control (X i) (c i) K := by
  obtain ⟨a,p,u⟩ := magClose (jointP g)
  obtain ⟨b,q,v⟩ := magClose (jointR g)
  obtain ⟨d,m,w⟩ := magClose (jointC g)
  have t := Blend.band g.box (t:=truth .y) (by norm_num)
  refine ⟨a+b+d,by positivity,?_⟩
  have l := (rateC g).left
  filter_upwards [u,v,w,ordered g.past g.box,g.fine,fast g,intervalR g,
    l.eventually (le_mem_nhds (show 3/100 < truth .y by linarith only [t.1])),
    l.eventually (ge_mem_nhds (show truth .y < 1/20 by linarith only [t.2]))]
    with i e j k o f r s y z
  refine ⟨o,f,r,⟨y,z⟩,s,?_⟩
  rw [budget,←g.generated_scale,add_mul,add_mul]
  exact add_le_add (add_le_add e j) k

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
