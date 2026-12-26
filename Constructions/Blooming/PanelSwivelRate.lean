import Blooming.PanelSwivelExact
import Blooming.PanelSwivelPoint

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

open Cert.Ref.Panel (parentC unitC perpF)
open Trend (refAt)
variable (g : Trend ℱ c X truth)
include g

theorem rateR : Near ℱ (precision X) (fun i => speed (X i) .R) (delta c X) 0 := by
  have a : 1 + dot (U truth .P) (U truth .P) ≠ 0 := by
    rw [show dot (U truth .P) (U truth .P) = 1 from (anchor _).1];norm_num
  have t := (Close.const ℱ (precision X) pole).dot (g.fixedR.1.rotation (fixedP g) a)
  refine t.change ?_ (fun i => recover (anchor _).1 (anchor _).2 _) ?_
  · intro i
    change _ = dot pole (vector (unitF (X i) .R) ((Finish.body (X i)).plane ((Finish.body (X i)).tree.parent (idxR (X i)))))
    rw [parentR]
    rfl
  simp [vector,cross_self,dot]

theorem rateC : Near ℱ (precision X) (fun i => speed (X i) .C)
    (fun i => refAt c X i .y) (truth .y) := by
  have v := (Trend.fixedC (ℱ:=ℱ) (X:=X) (c:=c) (v:=truth)).1
  have t := (Close.const ℱ (precision X) pole).dot
    (v.rotation g.fixedR.1 (Cert.Ref.Panel.face_sign g.box).1.ne')
  have z (p : PhysicalTest.Point) : dot pole (vector (U p .C) (U p .P)) = p .y := by
    rw [Cert.Ref.Panel.parentC,oldpole]
    exact recover (unitC _) (by rw [←oldpole p,perpF]) _
  refine t.change ?_ (fun i => z _) (z _)
  intro i
  change _ = dot pole (vector (unitF (X i) .C) ((Finish.body (X i)).plane ((Finish.body (X i)).tree.parent (idxC (X i)))))
  rw [Finish.Chain.parentC]
  rfl

theorem intervalR :
    ∀ᶠ i in ℱ, Angular.Sense.mark (c i) (X i).input * 73 / 100000 ≤ speed (X i) .R ∧
      speed (X i) .R ≤ Angular.Sense.mark (c i) (X i).input / 1000 := by
  filter_upwards [g.fine,g.precision_error (rateR g)] with i f b
  have p : 0 < Logic.M (Compact.Emit.register (X i).input) := by
    exact_mod_cast M_pos (X i).input
  have m : (1:ℝ) ≤ Logic.M (Compact.Emit.register (X i).input) := by
    exact_mod_cast (show 1 ≤ Logic.M (Compact.Emit.register (X i).input) from p)
  have w : Scale.eps (τ (c i) (X i).input) ≤ Angular.Sense.mark (c i) (X i).input :=
    le_mul_of_one_le_left (rates f.pos _).positive.le m
  unfold delta at b
  rw [delta_eq] at b
  constructor <;> linarith only [abs_le.mp b,f.tight (X i).input,w,(rates f.pos (X i).input).positive]

theorem slow : ∀ᶠ i in ℱ, 0 < speed (X i) .R ∧ speed (X i) .R ≤ Angular.Sense.mark (c i) (X i).input / 1000 := by
  filter_upwards [intervalR g] with i b
  have p : 0 < Angular.Sense.mark (c i) (X i).input := mul_pos (M_pos _) (rates (g.pos i) _).positive
  exact ⟨lt_of_lt_of_le (by positivity) b.1,b.2⟩

end
end Bloom.Plan.MeshCert.Accuracy.Swivel
