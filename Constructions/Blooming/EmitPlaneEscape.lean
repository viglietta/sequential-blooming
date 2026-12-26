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
open Angular.Sense.Local (A)
open Compact.Emit (register)
open Scale (eps nu)

open Realize.Skyline (TestPath)
open Realize (members tend_dot)
open Cert.Ref (Pt O)
open Contact (remains edgeScore)
open Pattern (W number)
open Spatial.Panel.Strip (rim)
set_option maxHeartbeats 500000

theorem shows {x : Sample} {s : Fin (dim x) → Time} (b : Working x s) :
    Realize.Shows x.specimen (Realize.Skyline.z false) s := by
  intro j
  exact (congrArg Subtype.val (b j)).trans (by
    simp only [Realize.Skyline.z,Bool.false_eq_true,ite_false];split <;> rfl)

def path : TestPath false := ⟨Realize.Skyline.step false,rfl⟩
variable (t : α → Time)
variable (g : Trend ℱ c X truth) {s : ∀ i, Fin (dim (X i)) → Time}
variable (w : ∀ i, Working (X i) (s i))
include g

theorem negligible {f : α → V} {p : V} (h : Tendsto f ℱ (𝓝 p)) :
    Tendsto (fun i => twist (pivot (X i)) (angle (X i) (t i)) (f i)) ℱ (𝓝 p) := by
  have a := (Near.zero _ (Swivel.rateR g).left).time_zero t
  have b := (Close.const ℱ (precision X) pole).smul (Near.same _ a.left)
  have y := Swivel.jointR g
  have q := (y.add (b.apply_turn ((Close.same (precision X) h).sub y))).left
  rw [zero_smul,sub_zero,zero_add,show turn 0 1 p = p by ext <;> simp [turn,cross]] at q
  exact q.congr' (Eventually.of_forall fun i => by
    dsimp only
    rw [turn_as]
    rfl)

include w
theorem swung {p : Pt} {P : α → V}
    (r : Tendsto P ℱ (𝓝 (Cert.Ref.Panel.delta truth p))) :
    Tendsto (fun i => viewW (X i) (run (X i) (s i) (t i)) (P i)) ℱ
      (𝓝 (Cert.Ref.Panel.delta truth (path.send p))) := by
  apply (negligible t g (Contact.swing path g.past g.box s r)).congr'
  filter_upwards [Finish.Chain.ordered g.past g.box] with i o
  rw [rotate (w i) o,←Contact.sameW (shows (w i))]
  rfl

theorem low {k : Nat} (e : k ∈ remains) :
    ∀ᶠ i in ℱ, Contact.signedA (X i) (run (X i) (s i) (t i)) k < 0 := by
  have m : k ∈ rim (some .a) :=
    (by decide +kernel : ∀ n ∈ remains, n ∈ rim (some .a)) k e
  have q := Realize.Skyline.landing (mode:=false) (j:=some .a) (g.past.flight g.box)
    (by decide) (by decide) m
  have u : Tendsto (fun i => ptA (X i) (run (X i) (s i) (t i)) k) ℱ
      (𝓝 (Cert.Ref.Panel.delta truth (Realize.Skyline.land (some .a) k))) := by
    apply q.congr'
    exact Eventually.of_forall fun i => by
      dsimp only
      erw [Release.fixed]
      exact (Realize.Skyline.exterior_route (X i).specimen (shows (w i))
        (j:=some .a) (by decide) ((X i).ptAt k)).symm
  have y := swung t g w (p:=Contact.risePt) (Contact.normalW g.past g.box)
  have b := swung t g w (P:=fun _ => 0) (p:=O) (by
    rw [Cert.Ref.Panel.delta,sub_self];exact tendsto_const_nhds)
  have j := Contact.compareA y b u (Contact.levelW g.past g.box) (Contact.shade_value path g.box k e)
  filter_upwards [j] with i v
  have m := Contact.at_image (body (X i)) (run (X i) (s i) (t i))
    (A (X i)) (Local.W (X i)) ((X i).ptAt k)
  exact m.symm.trans_lt (v.trans (by norm_num : (-1:ℝ) < 0))

omit g w in
private theorem under {P : α → V} {p : V}
    (e : Tendsto P ℱ (𝓝 p)) (u : edgeScore truth 0 p < -2) :
    ∀ᶠ i in ℱ, edgeScore truth 0 (P i) ≤ -1 := by
  obtain ⟨y,b,l⟩ := Contact.along_score truth 0
  rw [l] at u
  have a := (tend_dot (tendsto_const_nhds (x:=y)) e).add_const b
  filter_upwards [a.eventually (ge_mem_nhds (u.trans (by norm_num : (-2:ℝ)< -1)))] with i j
  rw [l]
  exact j

omit g w in
private theorem edge_from {p : Pt} {v : PhysicalTest.Point} (box : Cert.Brackets bounds v)
    (r : Cert.Expr.positive bounds (-Contact.reading 0 p-2) = true) :
    edgeScore v 0 (Cert.Ref.Panel.delta v p) < -2 := by
  have u := Contact.upper_bound (p:=p) (c:=0) (v:=v) box r
  rwa [show eval v 0 = 0 by change ((0:ℤ):ℝ) = _;norm_num] at u

set_option maxHeartbeats 2400000 in
theorem ceiling {p : Pt} {P : α → V}
    (h : Tendsto P ℱ (𝓝 (Cert.Ref.Panel.delta truth p)))
    (r : Cert.Expr.positive bounds (-Contact.reading 0 (path.send p)-2) = true) :
    ∀ᶠ i in ℱ, edgeScore truth 0 (viewW (X i) (run (X i) (s i) (t i)) (P i)) ≤ -1 := by
  apply under (swung t g w (p:=p) h)
  exact edge_from (v:=truth) (p:=path.send p) g.box r
end Release
end
end Bloom.Plan.MeshCert.Accuracy
