import Blooming.AngularSmallSenseQMomentum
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

namespace ReturnQ
open Scale

private theorem behind {P Q L : α → ℝ} {p q : ℝ}
    (a : Tendsto P ℱ (𝓝 p)) (b : Tendsto Q ℱ (𝓝 q))
    (c : Tendsto L ℱ atTop) (k : 0 < q) :
    ∀ᶠ i in ℱ, P i ≤ L i * Q i := by
  have e : p / q < p / q + 1 := lt_add_one _
  filter_upwards [(a.div b k.ne').eventually (ge_mem_nhds e),
    b.eventually (lt_mem_nhds k),c.eventually (eventually_ge_atTop (p/q+1))] with i u v w
  exact (div_le_iff₀ v).mp (u.trans w)

theorem kick_limit {A B R D : α → ℝ} {a b r : ℝ}
    (u : Tendsto A ℱ (𝓝 a)) (v : Tendsto B ℱ (𝓝 b))
    (w : Tendsto R ℱ (𝓝 r)) (y : Tendsto D ℱ (𝓝 0)) :
    Tendsto (fun i => PhysicalLock.Frame.kick (A i) (B i) (R i) (D i)) ℱ
      (𝓝 (PhysicalLock.Frame.kick a b r 0)) :=
  ((((tendsto_const_nhds (x:=(1:ℝ))).sub w).add (y.mul w)).mul u).add
    (((tendsto_const_nhds (x:=(2:ℝ))).sub y).mul v)

structure Good (x : Sample) (s : stages x.input) (L t : ℝ) : Prop where
  pause : slope L (frame x s)
  clipped : PhysicalLock.Frame.kick (frame x s).linear (frame x s).quadratic
    (Spatial.sq ((body x).hinge (idxQ x)).w) t ≤ 4000

variable {s₀ : ∀ i, stages (X i).input} {t : α → Time}

theorem enough (h : Trend ℱ c X truth)
    (k : ∀ i, Trace.Compute (Angular.Sense.flags (X i).input (s₀ i)))
    (b : Tendsto (fun i => (t i).val) ℱ (𝓝 0)) :
    ∀ᶠ i in ℱ, Good (X i) (s₀ i) (allowance (c i)) (t i).val := by
  have a := h.ramp k
  have d := h.acceleration_q k
  have u := h.size_q
  have v := ((tendsto_const_nhds (x:=(1:ℝ))).add u).pow 2
  have w := (tendsto_const_nhds (x:=(3:ℝ))).mul v
  have m := behind w (kick_limit a d u tendsto_const_nhds) h.allow speed.1
  have nn : 0 ≤ Panel.eval truth ReturnQ.r := Spatial.nonneg (pt truth ReturnQ.w)
  have r' := behind ((u.mul a).sub d).abs v h.allow (by positivity)
  have l := (kick_limit a d u b).eventually (ge_mem_nhds speed.2)
  filter_upwards [m,r',l] with i m' r'' l'
  exact ⟨⟨m',r''⟩,l'⟩

theorem instant_bound {z : ℚ} (f : Angular.Sense.Fine z (allowance z)) (v : Compact.Emit.Fixed) :
    (instant f v).val ≤ nu (cap v) (τ z v) := by
  have a := f.tiny v
  have m := (mul_le_mul_of_nonneg_left a.tiny (zero_le_one.trans f.large)).trans f.bound
  change allowance z * τ z v ^ 3 ≤ _
  rw [show allowance z * τ z v ^ 3 = allowance z * τ z v * τ z v ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (m.trans (by linarith only [a.big])) (sq_nonneg _)

end ReturnQ
end
end Bloom.Plan.MeshCert.Accuracy
