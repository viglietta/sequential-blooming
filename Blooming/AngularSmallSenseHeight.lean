import Blooming.AngularSmallSenseLipschitz
import Blooming.PanelResponse
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Spatial PhysicalLock
variable {h : Fine c L} {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}
  {mode : Reading.Phase} {q g : ℝ} {w : Bits v}
open Spatial.Panel
variable {a : Fan.Axes} {D : table v} {u : Fin (size v+16) → Time}

structure Footprint (_h : Fine c L) (v : Fixed) (a : Fan.Axes) (x : V) (r d : ℝ) : Prop where
  radial : |dot a.R x| ≤ 5000
  depth : |dot a.D x| ≤ 5000
  drift : |dot a.R x-r| + |dot a.D x-d| ≤ L * nu (cap v) (τ c v) / 100

theorem Fine.sensor (h : Fine c L) (v : Fixed) (large : 2000000000 ≤ L) :
    20000000 * (τ c v)^6 ≤ fault c v L / 100 := by
  have z : (τ c v)^6 ≤ err (cap v) (τ c v) := ((h.tiny v).products (le_refl (cap v))).2.2.2
  unfold fault
  linarith only [mul_le_mul_of_nonneg_right large
    ((pow_nonneg (h.tiny v).pos.le 6).trans z),z]

theorem height (h : Fine c L) (large : 2000000000 ≤ L)
    (sig : Signal c v (panel c v) a D)
    {x : V} (e : dot (D.plane (wall v)) x = D.offset (wall v))
    {r d : ℝ} (f : Footprint h v a x r d) (u : Fin (size v+16) → Time) :
    |dot a.S (mapW v D u x) - response c v (panel c v) (remaining (v:=v) u) r d +
      (1-(u (gate (size v))).val) * kappa (τ c v) * (dot a.R x-830)| ≤ fault c v L / 50 := by
  obtain ⟨y,b,_,_,k⟩ := sig u x e f.radial f.depth
  have same : mapW v D u x = y := by
    apply (D.action.inject u (D.tree.path (origin v)) _ _).mp
    change D.world u (origin v) _ = D.world u (origin v) y
    rw [mapW,Solid.common]
    exact b
  rw [same]
  have j := (affine_bound h (bounded (v:=v) u) (r:=dot a.R x) (d:=dot a.D x)
    (r':=r) (d':=d)).trans (mul_le_mul_of_nonneg_left f.drift (h.travel_pos v).le)
  have w := h.product v
  change L * travel c v * _ ≤ _ at w
  have z := k.trans (h.sensor v large)
  change |_ - _ + _ * kappa (τ c v) * _| ≤ _ at z
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp z,abs_le.mp j,w]

variable {f : Fin (size v+16+1)} {P : V} {r d offset : ℝ}

theorem gap_close (h : Fine c L) (large : 2000000000 ≤ L)
    (sig : Signal c v (panel c v) a D)
    (fp : Footprint h v a (projectW v D u f P) r d)
    (measure : |dot a.S (D.relative u f (origin v) P) - offset| ≤ fault c v L / 2) :
    |gapW v D u f P a - (response c v (panel c v) (remaining (v:=v) u) r d - offset -
      (1-(u (gate (size v))).val) * kappa (τ c v) * (dot a.R (projectW v D u f P)-830))| ≤
        fault c v L := by
  have y := height h large sig (projection v D u f P) fp u
  rw [reported] at y
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp measure,abs_le.mp y]

end
end Bloom.Angular.Sense
