import Blooming.PanelTwist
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

open Angular.Fan.Round
include g

omit g in
theorem pre_cot (c : ℚ) (v : Compact.Emit.Fixed) (d : Setup) :
    (build c v d).cot = d.cot := rfl

omit g in
theorem pre_full (c : ℚ) (v : Compact.Emit.Fixed) (d y : Setup) (h : ℚ) (t : d.u = y.u) :
    half (build c v d) h = half (build c v y) h :=
  norm_eq (Instrument.raw c v d) (Instrument.raw c v y) (Instrument.digits c v) h t

omit g in
theorem fill_cot (d : Setup) (x : ℚ) : (Instrument.fill d x).cot = cot x := rfl

omit g in
theorem aux_cot (c : ℚ) (v : Compact.Emit.Fixed) (d : Setup) (h x : ℚ)
    (r : x = half (build c v d) h) :
    (build c v (Instrument.fill d x)).cot = cot (half (build c v (Instrument.fill d x)) h) :=
  (pre_cot _ _ _).trans ((fill_cot d x).trans
    (congrArg cot (r.trans (pre_full c v d (Instrument.fill d x) h (Instrument.fill_u d x)))))

omit g in
theorem build_cot (c : ℚ) (v : Compact.Emit.Fixed) (d : Setup) (h : ℚ) :
    (build c v (Instrument.align c v d h)).cot =
      cot (half (build c v (Instrument.align c v d h)) h) :=
  aux_cot c v d h (half (build c v d) h) rfl

omit g in
theorem setup_cot (c : ℚ) (v : Compact.Emit.Fixed) (d : Setup) (y h : ℚ) :
    (build c v (Blend.fit c v d y h)).cot = cot (half (build c v (Blend.fit c v d y h)) h) :=
  build_cot c v (Blend.applyTo c v d y) h

omit g in
theorem agent_cot (c : ℚ) (v : Compact.Emit.Fixed) : (Forge.output c v).cot =
    cot (half (Forge.output c v) (Forge.agent c v .h)) :=
  setup_cot c v (Forge.parameters (Instrument.digits c v) (Forge.agent c v))
    (Forge.agent c v .y) (Forge.agent c v .h)

theorem cot_close : Accuracy.Near ℱ (precision X)
    (fun i => ((X i).seed.cot:ℝ)) (fun i => cotan (smallTurn (refAt c X i))) (cotan (smallTurn v)) := by
  have a := g.half_angle
  have k := (bounds24 g.box).1
  have den : 2*smallTurn v ≠ 0 := by positivity
  have w := ((Accuracy.Near.const _ _ 1).sub (a.mul a)).div ((Accuracy.Near.const _ _ 2).mul a) den
  refine w.change ?_ (fun i => by rw [cotan,pow_two]) (by rw [cotan,pow_two])
  intro i
  have e : (X i).seed.cot = cot (half (X i).seed (Forge.agent (c i) (X i).input .h)) := by
    rw [g.eq i];exact agent_cot _ _
  rw [e,cot,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,Rat.cast_mul,
    Rat.cast_mul,Rat.cast_ofNat,div_eq_mul_inv]

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
