import Blooming.CornerApproachFirst
import Blooming.CornerFinishLanding
import Blooming.CornerApproachCBands

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Transit.GateC
open Cert.Ref (Pt)
open Code (source)
open PostT (top top_bound)

def slope (n w : V) (f : Bool) := cross n w + if f then cross (cross n w) w else 0

theorem cyclic (n w y : V) : dot (cross n w) y = dot n (cross w y) := by
  simp [dot,cross];ring

def slopeForm (n w : Pt) (f : Bool) :=
  if f then Cert.V.cross n w + Cert.V.cross (Cert.V.cross n w) w else Cert.V.cross n w

theorem eval_slope (v : PhysicalTest.Point) (n w : Pt) (f : Bool) :
    pt v (slopeForm n w f) = slope (pt v n) (pt v w) f := by
  cases f <;> simp [slopeForm,slope,Cert.Ref.Panel.add_pt,Cert.Ref.Panel.cross_pt]

def slopeCheck (k : Token) (f : Bool) :=
  Cert.Expr.positive bounds (Cert.V.dot
    (slopeForm (Cert.Ref.unit Cert.Ref.a.N) (Code.axis .C) f)
    (Code.hub .C-source k))

set_option maxHeartbeats 18000000 in
theorem checked : ∀ f, top.all (fun k => slopeCheck k f) = true := by decide +kernel

attribute [local irreducible] Code.source Code.axis Code.hub Cert.Expr.positive

theorem calc_dir (box : Cert.Brackets bounds v) {k : Token} (e : k ∈ top) (f : Bool) :
    0 < dot (slope (U v .a) (axisLimit v .C) f) (pinLimit v .C - target v k) := by
  have q := List.all_eq_true.mp (checked f) k e
  unfold slopeCheck at q
  have m := Cert.Expr.pos Cert.realRoot box q
  change 0 < eval v (Cert.V.dot (slopeForm (Cert.Ref.unit Cert.Ref.a.N) (Code.axis .C) f)
    (Code.hub .C - source k)) at m
  rw [Cert.Ref.Panel.dot_eval,eval_slope,Cert.Ref.Panel.sub_pt,Code.pt_axis,Code.pt_source] at m
  unfold Code.hub at m
  exact m

def dirC (x : Sample) (f : Bool) := slope (x.specimen.plane (some .a))
  ((body x).hinge (x.specimen.index .C)).w f

def Slanted (x : Sample) := ∀ y, (body x).onFace (x.specimen.index .T).succ y →
  ∀ f, 0 < dot (dirC x f) (x.specimen.node (pivot .C) - y)

theorem slanted (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Slanted (X i) := by
  have a := (h.legacy box).corners.normal box (f:=.a) (by decide)
  have c := (full h box).fixed.axes .C (by decide)
  have b := tend_cross a c
  have g (k : Token) (f : Bool) : ∀ᶠ i in ℱ, k ∈ top →
      0 < dot (dirC (X i) f) ((X i).specimen.node (pivot .C) - sample (X i) k) := by
    by_cases e : k ∈ top
    · have s : Tendsto (fun i => dirC (X i) f) ℱ
          (𝓝 (slope (U v .a) (axisLimit v .C) f)) := by
        cases f
        · simpa only [dirC,slope,Bool.false_eq_true,ite_false,add_zero] using! b
        exact b.add (tend_cross b c)
      have l := ((full h box).fixed.pin .C).sub (sample_limit h box k)
      exact ((tend_dot s l).eventually (lt_mem_nhds (calc_dir box e f))).mono fun _ z _ => z
    exact Eventually.of_forall fun _ m => (e m).elim
  filter_upwards [eventually_all.mpr (fun k => eventually_all.mpr (g k))]
    with i p y hy f
  let x := X i
  let r := dirC x f
  let d := x.specimen.node (pivot .C)
  have u : Linear (fun z => dot r (d-z)) := by
    refine ⟨-r,dot r d,fun z => ?_⟩
    simp [dot];ring
  have e : (body x).onFace (number (Pattern.label .T)) y := hy
  obtain ⟨k,u,z⟩ := least e u
  exact (p k f (top_bound u)).trans_le z

end Transit.GateC
end Finish
end
end Bloom.Plan.MeshCert
