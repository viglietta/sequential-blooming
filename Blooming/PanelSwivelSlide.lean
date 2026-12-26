import Blooming.PanelSwivelCertified
import Blooming.PanelSwivelAlign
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

open Dock (prefixQ center Aligned Offset)
open Release (twist)
open Scale (nu)
open Set
variable {z : ℚ} {K : ℝ} {r : stages x.input} {i : Fin (dim x)}

open Angular.Sense.Local (viewed UpperSite22 Scan22)
open Cert.Ref.Tangent (Y tip)
open Release (normalB)
open Trend (refAt)
open Realize (tend_dot)
variable {s : ∀ i, Fin (dim (X i)) → Time} {y : α → V}
variable (g : Trend ℱ c X truth)

variable {a b : Fin (dim x) → Time} {p v : V} {d : ℝ}

theorem measured (e : viewed x b 4 = Release.twist v d (viewed x a 4))
    (u : PhysicalTest.Point) :
    Angular.Sense.Local.height x u b 4 - Angular.Sense.Local.height x u a 4 =
      numerator (da (viewed x a 4-v)) (db (viewed x a 4-v)) d / (1+d^2) ∧
    Angular.Sense.Local.shade x u b 4 - Angular.Sense.Local.shade x u a 4 =
      numerator (dj (viewed x a 4-v)) (dk (viewed x a 4-v)) d / (1+d^2) := by
  unfold Angular.Sense.Local.height Angular.Sense.Local.shade
  simp only [Trend.same_g u truth,Trend.same_q u truth,e]
  rw [Release.sensor_step,Release.edge_step]
  unfold Release.delta numerator da db dj dk
  constructor <;> ring

def span (z : ℚ) (x : Sample) := Angular.Sense.mark z x.input * 73 / 100000

theorem span_range (f : Fine z (allowance z)) (x : Sample) :
    0 ≤ span z x ∧ span z x ≤ travel z x.input := by
  have w := mark_travel f x.input
  unfold span
  constructor <;> linarith only [w]

variable {t : ℝ → Time} {s₀ : Time} {u : ℝ → ℝ}

structure Slide (x : Sample) (z : ℚ) (K : ℝ) (r : stages x.input) (i : Fin (dim x))
    (v : V) (s₀ : Time) (t : ℝ → Time) (u : ℝ → ℝ) : Prop where
  near : Dock.Nearby x z K (time.sweep r i s₀)
  close : mag v ≤ budget z K x
  cont : Continuous fun l => (t l).val
  top : ∀ l, time.sweep r i (t l) (Contact.high x) = time.finish
  bounds : ∀ l, |u l| ≤ travel z x.input
  turn : ∀ l k, viewed x (time.sweep r i (t l)) k =
    Release.twist v (u l) (viewed x (time.sweep r i s₀) k)

namespace Slide
variable (w : Slide x z K r i v s₀ t u) (cert : Certified x z K)

def probe (w : Slide x z K r i v s₀ t u) (l : ℝ) : Query x z K :=
  ⟨_,_,_,_,w.near,w.close,(w.bounds l).trans (le_abs_self _),w.turn l⟩
def scan (w : Slide x z K r i v s₀ t u) (cert : Certified x z K) : Dock.Survey x r i z :=
  ⟨t,w.cont,fun l => (cert (w.probe l)).2 (w.top l)⟩

include cert w
theorem good : GoodArc z x (viewed x (time.sweep r i s₀) 4-v) :=
  (cert (w.probe 0)).1
end Slide

def prior (z : ℚ) (x : Sample) (l : ℝ) :=
  -((phase (1-l)).val * (travel z x.input/100))
def after (z : ℚ) (x : Sample) (l : ℝ) := (phase l).val * span z x

theorem prior_bound (f : Fine z (allowance z)) (x : Sample) (l : ℝ) :
    0 ≤ -prior z x l ∧ -prior z x l ≤ travel z x.input := by
  rw [prior,neg_neg]
  have m := f.travel_pos x.input
  have b := (phase (1-l)).property
  exact ⟨mul_nonneg b.1 (by positivity),by linarith only [m,mul_le_mul_of_nonneg_right b.2 m.le]⟩

theorem after_bound (f : Fine z (allowance z)) (x : Sample) (l : ℝ) :
    0 ≤ after z x l ∧ after z x l ≤ span z x := by
  have b := (phase l).property
  exact ⟨mul_nonneg b.1 (span_range f x).1,mul_le_of_le_one_left (span_range f x).1 b.2⟩

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
