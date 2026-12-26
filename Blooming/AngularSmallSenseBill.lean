import Blooming.AngularSmallSenseGround
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local

theorem simple_error (h : Trend ℱ c X v) {f g : α → ℝ} {r : ℝ}
    (m : Near ℱ (precision X) f g r) {a : ℝ} (p : 0 < a) :
    ∀ᶠ i in ℱ, |f i-g i| ≤ fault (c i) (X i).input (allowance (c i)) / a := by
  obtain ⟨K,hk,m⟩ := m.bound
  filter_upwards [m,h.allow.eventually (eventually_ge_atTop (a*K)),h.fine] with i t u y
  apply t.trans
  rw [le_div_iff₀ p]
  have l : (X i).t = τ (c i) (X i).input := by rw [Sample.t,h.eq i];rfl
  have e := ((y.tiny (X i).input).products (le_refl (cap (X i).input))).2.2.2
  have b : 0 ≤ τ (c i) (X i).input ^ 6 := pow_nonneg (y.tiny (X i).input).pos.le _
  change K * |(X i).t ^ 6| * a ≤ _
  rw [l,abs_of_nonneg b]
  unfold fault
  change τ (c i) (X i).input ^ 6 ≤ _ at e
  linarith only [mul_le_mul u e b (by linarith only [y.large] : 0 ≤ allowance (c i))]

variable {s : ∀ i, Fin (dim (X i)) → Time}
structure PoseQ (ℱ : Filter α) (c : α → ℚ) (X : α → Sample)
    (v : PhysicalTest.Point) (s : ∀ i, Fin (dim (X i)) → Time) : Prop where
  stationary : ∀ᶠ i in ℱ, FixedBase (X i) (s i)
  plane : Close ℱ (precision X) (fun i => vectorQ (X i) (s i))
    (fun i => pt (Trial.base (c i) (X i).input) Tangent.normal) (pt v Tangent.normal)
  offset : Near ℱ (precision X) (fun i => shiftQ (X i) (s i)) (fun _ => 0) 0

def levelQ (x : Sample) (s : Fin (dim x) → Time) (k : ℕ) :=
  dot x.axes.S ((body x).relative s (A x) (origin x.input) (x.ptAt k))

theorem PoseQ.close (p : PoseQ ℱ c X v s) (h : Trend ℱ c X v)
    (k : ℕ) (hk : k = 22 ∨ k = 23) :
    ∀ᶠ i in ℱ, |levelQ (X i) (s i) k - dot (real (X i).seed.probe) ((X i).ptAt k)| ≤
        fault (c i) (X i).input (allowance (c i)) / 2 := by
  have j : Tendsto (fun i => (X i).ptAt k) ℱ (𝓝 (Panel.relative v k)) :=
    (h.past.legacy h.box).corners k (by rcases hk with rfl|rfl <;> decide)
  have m := ((p.plane.trans h.axis_probe.symm).dot (Close.same (precision X) j)).sub p.offset
  filter_upwards [p.stationary,simple_error h m (by norm_num : (0:ℝ)<2)] with i a b
  have l := level_ground a ((X i).ptAt k)
  change levelQ (X i) (s i) k = _ at l
  rw [l]
  simpa only [sub_zero] using b

end
end Bloom.Plan.MeshCert.Accuracy
