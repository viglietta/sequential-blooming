import Blooming.EmitPlaneDamping
import Blooming.EmitPlaneMargins
import Blooming.EmitPlaneRidge
import Blooming.PanelSwivelRate
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Release
open Swivel (pole)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Scale (eps nu)

variable (g : Trend ℱ c X truth) {s : ∀ i, Fin (dim (X i)) → Time}
variable (w : ∀ i, Working (X i) (s i))
include g

theorem angles : ∀ᶠ i in ℱ, ∀ t : Time, 0 ≤ angle (X i) t ∧
    angle (X i) t ≤ Angular.Sense.mark (c i) (X i).input / 1000 ∧
    angle (X i) t ≤ travel (c i) (X i).input := by
  filter_upwards [Swivel.slow g] with i v t
  have y := (mul_le_of_le_one_left v.1.le t.property.2).trans v.2
  have q := budget (g.pos i) (X i).input
  exact ⟨mul_nonneg t.property.1 v.1.le,y,y.trans (by linarith only [q])⟩

theorem centered {p : V} {P : α → V} (u : Close ℱ (shift X) P (fun _ => p) p) :
    Close ℱ (shift X) (fun i => P i - pivot (X i)) (fun _ => p) p :=
  (u.sub (Swivel.jointR g).aspect).change (fun _ => rfl) (fun _ => sub_zero _) (sub_zero _)

include w
theorem gap_change {k : ℕ} {a : V}
    (q : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => a) a) :
    ∀ᶠ i in ℱ, ∀ t : Time,
    |Contact.signedA (X i) (run (X i) (s i) t) k - Contact.signedA (X i) (s i) k -
      2 * angle (X i) t * dot (cross pole (pt truth Cert.Ref.Tangent.normal)) a| ≤
      4 * fault (c i) (X i).input (allowance (c i)) := by
  have j := (g.window (fun i => (w i).viewing) (fun i => (w i).base)).1
  have n := j.transport g g.wallNormal.left j.normal
  have p := centered g (j.spot g q)
  have b := Close.const ℱ (shift X) pole
  have c₁ := b.cross n
  have u := control g (c₁.dot p) ((b.cross c₁).dot p)
  filter_upwards [u,angles g,Finish.Chain.ordered g.past g.box] with i l r o t
  rw [shiftA (w i) o]
  exact l _ (r t).1 (r t).2.2

theorem tip_change :
    ∀ᶠ i in ℱ, ∀ t : Time,
    |Local.shade (X i) truth (run (X i) (s i) t) 4 - Local.shade (X i) truth (s i) 4| ≤
      4 * fault (c i) (X i).input (allowance (c i)) ∧
    |Local.height (X i) truth (run (X i) (s i) t) 4 - Local.height (X i) truth (s i) 4 -
      2 * angle (X i) t * dot (cross pole (pt truth tip)) (pt truth Y)| ≤
      4 * fault (c i) (X i).input (allowance (c i)) := by
  have d := g.travel_tip (fun i => (w i).viewing) (k:=4) g.side4
  rw [Secant.at_four g.box] at d
  have p := centered g d
  have b := Close.const ℱ (shift X) pole
  have c₁ := b.cross p
  have c₂ := b.cross c₁
  have u := fun v => control g (c₁.dot (Close.const ℱ (shift X) v)) (c₂.dot (Close.const ℱ (shift X) v))
  filter_upwards [u normalB,u (pt truth Y),angles g,Finish.Chain.ordered g.past g.box]
    with i l m r o t
  have y : viewed (X i) (run (X i) (s i) t) 4 =
      twist (pivot (X i)) (angle (X i) t) (viewed (X i) (s i) 4) :=
    rotate (w i) o _ _
  simp only [Local.shade,Local.height,y,edge_step,sensor_step]
  have e := l _ (r t).1 (r t).2.2
  rw [stationary,mul_zero,sub_zero] at e
  exact ⟨e,m _ (r t).1 (r t).2.2⟩
end Release
end
end Bloom.Plan.MeshCert.Accuracy
