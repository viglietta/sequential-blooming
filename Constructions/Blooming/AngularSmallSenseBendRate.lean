import Blooming.AngularSmallSenseDip
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

open Cert.Ref.Tangent (normal)
open Scale
namespace Dock

def axle := pt truth Cert.Ref.F
def field (z : ℚ) (x : Sample) := pt (Trial.base z x.input) normal
def curveA (z : ℚ) (x : Sample) := accelAt axle (field z x) (Trial.anchor z x.input)
def curveB (z : ℚ) (x : Sample) := max 0 (Trial.derivative (Trial.base z x.input) (Trial.anchor z x.input))
def swing (z : ℚ) (x : Sample) := bend (curveA z x) (curveB z x)

theorem axle_at (p : PhysicalTest.Point) : pt p Cert.Ref.F = axle := by
  change PanelB.P p Cert.Ref.F = PanelB.P truth Cert.Ref.F
  rw [PanelB.direction,PanelB.direction]

theorem depth_at (z : ℚ) (x : Sample) (a : 1 ≤ curveA z x) :
    dot (turn axle (-(swing z x)) (field z x)) (Trial.anchor z x.input) =
      dot (field z x) (Trial.anchor z x.input) + drop (curveA z x) (curveB z x) := by
  have e : curveB z x = max 0 (rateAt axle (field z x) (Trial.anchor z x.input)) := by
    unfold curveB Trial.derivative
    rw [axle_at]
    rfl
  unfold swing
  rw [e]
  exact at_bend (Panel.unitF truth) (zero_lt_one.trans_le a)

structure Rated (z : ℚ) (x : Sample) : Prop where
  lower : 1 ≤ curveA z x
  valid : Angular.Sense.shifted z x.input (allowance z) .entry (curveA z x) (curveB z x)
  range : 0 ≤ swing z x ∧ swing z x ≤ 100*nu (cap x.input) (τ z x.input)

end Dock
open Dock
namespace Trend
variable (h : Trend ℱ c X truth)
include h

theorem rated :
    ∀ᶠ i in ℱ, Rated (c i) (X i) := by
  have n := h.axis_probe.aspect.symm.trans h.probe_near
  have p := h.corner22.aspect.symm.trans h.side22
  let f := Close.const ℱ (shift X) axle
  have y := ((n.dot p).sub ((f.dot n).mul (f.dot p))).trans
    (h.measured_constant Forge.accel_ok).aspect.symm
  have g := aspect_error h y (by norm_num : (0:ℝ)<1)
  filter_upwards [g,h.fine] with i d q
  let z := c i
  let x := X i
  let a := curveA z x
  let u := nu (cap x.input) (τ z x.input)
  have t : |a - acceleration z x.input| ≤ allowance z * u := by
    rw [div_one] at d
    exact d
  have l : 1 ≤ a := by
    have j : allowance z * u ≤ 1/1000000 := q.capped x.input
    linarith only [abs_le.mp t,j,(accel_fit z x.input).1]
  let w := (Forge.velocity z x.input:ℝ)
  have v : 0 ≤ w ∧ w ≤ 24*u := Forge.speed q.pos q.limit x.input
  have r := Trial.derivative_data q (h.lim i) x.input
    (b:=Trial.derivative (Trial.base z x.input) (Trial.anchor z x.input))
    (by rw [sub_self,abs_zero];exact half_pos (mul_pos (zero_lt_one.trans_le q.large)
      (q.travel_pos _)) |>.le)
  have e : |curveB z x - w| ≤ allowance z * travel z x.input := by
    unfold curveB
    rw [abs_le]
    exact ⟨by linarith only [le_max_right (0:ℝ) (Trial.derivative (Trial.base z x.input)
      (Trial.anchor z x.input)),abs_le.mp r], sub_le_iff_le_add.mpr (max_le
      (add_nonneg (mul_nonneg (zero_le_one.trans q.large) (q.travel_pos _).le) v.1)
      (sub_le_iff_le_add.mp (abs_le.mp r).2))⟩
  have b : curveB z x ≤ 100*u := by
    have m : |Trial.derivative (Trial.base z x.input) (Trial.anchor z x.input) - w| ≤
        travel z x.input / 100 := (Trial.residual q (h.lim i) x.input).2.2
    have y : travel z x.input ≤ u := q.travel_nu _
    exact max_le (by linarith only [v]) (by linarith only [v,y,abs_le.mp m])
  exact ⟨l,⟨t,e⟩,bend_range l (le_max_left _ _) b⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
