import Blooming.AngularSmallSenseGuideMove
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local

variable {s : ∀ i, Fin (dim (X i)) → Time}

structure SheetQ (ℱ : Filter α) (c : α → ℚ) (X : α → Sample)
    (v : PhysicalTest.Point) (s : ∀ i, Fin (dim (X i)) → Time) : Prop where
  stationary : ∀ i, Base (X i) (s i)
  plane : Close ℱ (precision X) (fun i => vectorQ (X i) (s i))
    (fun i => pt (Trial.base (c i) (X i).input) Tangent.normal) (pt v Tangent.normal)
  offset : Near ℱ (precision X) (fun i => shiftQ (X i) (s i)) (fun _ => 0) 0

theorem place_level (x : Sample) (z : Fin (dim x) → Time) (k : ℕ) :
    levelQ x z k = dot (vectorQ x z) ((body x).world z (A x) (x.ptAt k)) - shiftQ x z := by
  let d := body x
  let f := A x
  let g := origin x.input
  let p := x.ptAt k
  let a := x.axes.S
  have u : dot (d.world z g a - d.world z g 0) (d.world z f p - d.world z g 0) =
      dot a (d.relative z f g p) := by
    have w := Contact.paired d z g a 0 (d.relative z f g p) 0
    rw [Solid.common d z f g p,sub_zero,sub_zero] at w
    exact w
  exact u.symm.trans (Solid.dot_diff _ _ _)

theorem SheetQ.close (p : SheetQ ℱ c X v s) (h : Trend ℱ c X v)
    (k : ℕ) (hk : k = 22 ∨ k = 23) :
    ∀ᶠ i in ℱ, |levelQ (X i) (s i) k - dot (real (X i).seed.probe) ((X i).ptAt k)| ≤
        fault (c i) (X i).input (allowance (c i)) / 2 := by
  have j : Tendsto (fun i => (X i).ptAt k) ℱ (𝓝 (Panel.relative v k)) :=
    (h.past.legacy h.box).corners k (by rcases hk with rfl|rfl <;> decide)
  have m := ((p.plane.trans h.axis_probe.symm).dot (h.backing p.stationary j)).sub p.offset
  filter_upwards [simple_error h m (by norm_num : (0:ℝ)<2)] with i b
  rw [place_level]
  simpa only [sub_zero] using b

def LowCap (z : ℚ) (x : Sample) (u : Fin (dim x) → Time) :=
  |levelQ x u 22 - lowCap z x.input| ≤ fault z x.input (allowance z)/2
def HighCap (z : ℚ) (x : Sample) (u : Fin (dim x) → Time) :=
  |levelQ x u 23 - highCap z x.input| ≤ fault z x.input (allowance z)/2

theorem SheetQ.twin (p : SheetQ ℱ c X v s) (h : Trend ℱ c X v) :
    ∀ᶠ i in ℱ, LowCap (c i) (X i) (s i) ∧ HighCap (c i) (X i) (s i) := by
  filter_upwards [p.close h _ (Or.inl rfl),p.close h _ (Or.inr rfl)] with i l r
  obtain ⟨a,b,_⟩ := Past.cap_points (X i)
  rw [a,h.eq i] at l
  rw [b,h.eq i] at r
  exact ⟨l,r⟩

end
end Bloom.Plan.MeshCert.Accuracy
