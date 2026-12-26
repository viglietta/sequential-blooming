import Blooming.EmitPlaneProjection
import Blooming.EmitPlaneGain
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

def Protected (x : Sample) (s : Fin (dim x) → Time) :=
  (∀ t, Contact.signedA x (run x s t) 22 < 0 ∧ Contact.signedA x (run x s t) 23 < 0 ∧
    Local.shade x truth (run x s t) 4 < 0) ∧
  0 < Local.height x truth (run x s time.finish) 4

private theorem lower {A p e B q r : ℝ} (m : A < -e/60) (p₀ : 0 < e)
    (f : B ≤ e/1000000) (y : |p-A-q*r| ≤ 4*B) (z : r = 0) : p < 0 := by
  rw [z,mul_zero] at y
  linarith only [m,p₀,f,abs_le.mp y]

private theorem second {A p e B m t r : ℝ} (y : A < -m/100) (p₀ : 0 < e) (p₁ : e ≤ m)
    (f : B ≤ e/1000000) (d : |p-A-2*t*r| ≤ 4*B) (a : 0 ≤ t) (b : t ≤ m/1000)
    (z : r < 2) : p < 0 := by
  linarith only [y,p₀,p₁,f,abs_le.mp d,mul_le_mul_of_nonneg_left z.le a,b]

private theorem top {A p e B : ℝ} (m : A < -e/10) (p₀ : 0 < e)
    (f : B ≤ e/1000000) (y : |p-A| ≤ 4*B) : p < 0 := by
  linarith only [m,p₀,f,abs_le.mp y]

private theorem crossed {A p e B m t r : ℝ} (y : -0.60*m < A) (p₀ : 0 < e) (p₁ : e ≤ m)
    (f : B ≤ e/1000000) (d : |p-A-2*t*r| ≤ 4*B)
    (a : m*73/100000 ≤ t) (z : 850 < r) : 0 < p := by
  have w : 0 < t := by linarith only [a,p₀,p₁]
  linarith only [y,p₀,p₁,f,abs_le.mp d,mul_le_mul_of_nonneg_left z.le w.le,a]

variable (g : Trend ℱ c X truth) {s : ∀ i, Fin (dim (X i)) → Time}
variable (w : ∀ i, Working (X i) (s i))
include g
include w
theorem protection :
    ∀ᶠ i in ℱ, ∀ y : Bits (X i).input, Logic.Exit (register (X i).input) y →
      remaining (v:=(X i).input) (s i) = fractions (X i).input y →
      Protected (X i) (s i) := by
  have v := fun i => (w i).viewing
  filter_upwards [g.fine,g.allow.eventually (eventually_ge_atTop 2000000000),
    g.work v (fun i => (w i).base),g.upper_transfer v (fun i => (w i).open_gate),
    (g.gain_limit s).eventually (lt_mem_nhds (by norm_num : (-2:ℝ) < -1)),
    gap_change g w (k:=22) g.side22,gap_change g w (k:=23) g.side23,
    tip_change g w,angles g,Swivel.intervalR g] with i f big a b c₁ j k t r u y d h
  obtain ⟨m,n,o,e⟩ := signs (g.lim i) (g.eq i) big (w i) (a f) (b f) c₁ d h
  have l := f.tight (X i).input
  obtain ⟨p,q,_⟩ := budget f.pos (X i).input
  constructor
  · intro z
    exact ⟨lower m p l (j z) left,second n p q l (k z) (r z).1 (r z).2.1 right,top o p l (t z).1⟩
  have m : angle (X i) time.finish = Swivel.speed (X i) .R := one_mul _
  have y := (t time.finish).2
  rw [m] at y
  exact crossed e p q l y u.1 rapid

omit g w in
theorem initial (x : Sample) (y : Bits x.input) :
    Working x (time.rest (Route.set (register x.input) Route.work y)) ∧
      remaining (v:=x.input) (time.rest (Route.set (register x.input) Route.work y)) =
        fractions x.input y := by
  constructor
  · intro j
    simp [Route.set,Clock.rest]
  rw [data_rest]
  simp [Angular.Sense.code,Reading.register,Route.set]

omit w in
theorem all_safe : ∀ᶠ i in ℱ, ∀ y, Logic.Exit (register (X i).input) y →
    Protected (X i) (time.rest (Route.set (register (X i).input) Route.work y)) := by
  apply Contact.throughout (fun i => Forge.chosen (X i).input)
  intro y
  have q := fun i => initial (X i) (y i)
  exact (protection g (s:=fun i => time.rest (Route.set (register (X i).input) Route.work (y i)))
    (fun i => (q i).1)).mono fun i e t => e _ t (q i).2

omit g w in
theorem ready : Forge.Stable EndState := by
  intro c X g
  filter_upwards [all_safe g] with i e y t
  have u := e y t
  obtain ⟨a,b,z⟩ := u.1 time.finish
  exact ⟨u.2,z,a,b⟩
end Release
end
end Bloom.Plan.MeshCert.Accuracy
