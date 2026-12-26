import Blooming.PanelResponseLimit
import Blooming.AngularSmallSenseDrifting
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Realize Target
open Cert.Ref.Panel (pt U)
open Cert.Ref (bounds)
open Pattern
namespace Trend
variable (g : Trend ℱ c X v)

open Trace (Flag)
open Angular.Fan (transport_sub transport_smul)

open Angular.Sense.Local
variable {s : ∀ i, Fin (dim (X i)) → Time}

theorem direct {x : Sample} {t : ℚ} {L : ℝ} (h : Fine t L)
    (big : 2000000000 ≤ L) (e : x.seed = Forge.output t x.input) (b : Local.Box x)
    (s : Fin (dim x) → Time) (o : (s (Spatial.Panel.gate (size x.input))).val = 1) :
    |tipS x s| ≤ travel t x.input * 11001 := by
  have m : |dot x.axes.R (x.ptAt 4)| ≤ 5000 := abs_le.mpr (by constructor <;> linarith only [b.tip])
  have n : |dot x.axes.D (x.ptAt 4)| ≤ 5000 := abs_le.mpr (by constructor <;> linarith only [b.high])
  obtain ⟨y,r,_,_,a⟩ := generated_signal h.pos h.limit e s (x.ptAt 4) (W4 x).2 m n
  have same : tip4 x s = y := by
    apply ((body x).action.inject s ((body x).tree.path (origin x.input)) _ _).mp
    exact ((body x).common s (wall x.input) (origin x.input) (x.ptAt 4)).trans r
  rw [o,sub_self,zero_mul,zero_mul,add_zero] at a
  have q := a.trans (tip_size h big x.input)
  have z := response_le h (bounded (v:=x.input) s) m n
  rw [tipS,same]
  have aux {w m a : ℝ} (p : |w-m| ≤ a) (r : |m| ≤ a*11000) :
      |w| ≤ a*11001 := by rw [abs_le];constructor <;> linarith only [abs_le.mp p,abs_le.mp r]
  exact aux q z

include g
theorem precision_error {f j : α → ℝ} {r : ℝ}
    (m : Near ℱ (precision X) f j r) :
    ∀ᶠ i in ℱ, |f i-j i| ≤ fault (c i) (X i).input (allowance (c i)) / 100 := by
  obtain ⟨K,hk,m⟩ := m.bound
  filter_upwards [m,g.allow.eventually (eventually_ge_atTop (100*K)),g.fine] with i t u y
  apply t.trans
  have l : (X i).t = τ (c i) (X i).input := by rw [Sample.t,g.eq i];rfl
  have a := (y.tiny (X i).input).products (le_refl (cap (X i).input))
  unfold precision fault
  rw [l,abs_of_nonneg (by positivity : 0 ≤ (τ (c i) (X i).input)^6)]
  have b := mul_le_mul_of_nonneg_left a.2.2.2 hk
  have d := mul_le_mul_of_nonneg_right u ((pow_nonneg (y.tiny _).pos.le 6).trans a.2.2.2)
  unfold Scale.offset at b
  linarith only [b,d]

theorem shift_error (o : ∀ i, (s i (Spatial.Panel.gate (size (X i).input))).val = 1)
    {f j : α → ℝ} {r : ℝ} (m : Near ℱ (shift X) f j r) :
    ∀ᶠ i in ℱ, |(f i-j i) * tipS (X i) (s i)| ≤
      fault (c i) (X i).input (allowance (c i)) / 100 := by
  filter_upwards [aspect_error g m (a:=1100100) (by norm_num),
    g.allow.eventually (eventually_ge_atTop 2000000000),g.fine,Local.stable g.box g.past]
      with i t u y b
  have a := direct y u (g.eq i) b (s i) (o i)
  have h := mul_le_mul t a (abs_nonneg _) ((abs_nonneg _).trans t)
  rw [abs_mul]
  apply h.trans
  unfold travel
  linarith only [y.product (X i).input]

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
