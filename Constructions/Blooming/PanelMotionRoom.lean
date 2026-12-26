import Blooming.PanelMotionEntry
import Blooming.PanelMotion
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
namespace Motion
open Release (carried delta)
open Swivel (pole speed drive feed)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

open Spatial.Solid (put)
open Finish.Chain (idxP idxR R P Order)
open Pattern (number)
variable {x : Sample} {s : Fin (dim x) → Time}

open Scale (leftDrop)

theorem room {m d u e f k L D N : ℝ}
    (p : 0 < e) (t : f ≤ e/1000000) (l : e ≤ k*e) (r : D ≤ k) (z : 0 ≤ D)
    (b : L * (k * e) * N ≤ f) (n : m < 0) (y : |m - -1| ≤ L*N/1)
    (h : e * (D + 1/8) ≤ u) (a : |m*d-u| ≤ f) :
    d < -(e*D + e/100) := by
  have v : 0 ≤ L*N := by linarith only [(abs_nonneg _).trans y]
  have e₀ : 0 ≤ e*D + e/100 := by positivity
  have e₁ : e*D + e/100 ≤ 2*(k*e) := by
    linarith only [p,l,mul_le_mul_of_nonneg_right r p.le]
  have c₀ := mul_le_mul_of_nonneg_right (abs_le.mp y).1 e₀
  have c₁ := mul_le_mul_of_nonneg_left e₁ v
  by_contra! hh
  linarith only [mul_le_mul_of_nonpos_left hh n.le,c₀,c₁,p,b,t,h,abs_le.mp a]

abbrev loaded (x : Sample) (s : Fin (dim x) → Time) (z : ℚ) :=
  Pass.buffered z x.input (remaining (v:=x.input) s)

variable (g : Trend ℱ c X truth) {u : ∀ i, Fin (dim (X i)) → Time}
variable (w : ∀ i, Working (X i) (u i))
include g w

theorem space22 :
    ∀ᶠ i in ℱ, loaded (X i) (u i) (c i) →
      Contact.signedA (X i) (u i) 22 <
      -(eps (τ (c i) (X i).input) * leftDrop (register (X i).input) +
        eps (τ (c i) (X i).input)/100) := by
  have a := fun i => (w i).viewing
  have b := fun i => (w i).base
  have j := (g.window a b).1
  filter_upwards [g.fine,g.allow.eventually (eventually_ge_atTop 2000000000),
    g.work a b,aspect_error g (j.down g) zero_lt_one] with i f big t y h
  have e := (t f).first
  have k := generated_signal f.pos f.limit (g.eq i)
  have d := lower_open f big k e.position e.gap (w i).open_gate
  obtain ⟨p,l,r⟩ := Release.budget f.pos (X i).input
  obtain ⟨q,b₀⟩ := Scale.drop_range (register (X i).input)
  exact room p (f.tight _) (l.trans r) b₀ q.le (f.product _) (t f).negative y h.2 d

end Motion
end
end Bloom.Plan.MeshCert.Accuracy
