import Blooming.EmitPlanePrecision
import Blooming.AngularSmallRoundNorm

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Compact.Emit
open Target (PointQ)
open Cert.Ref.Axes (Group)
noncomputable section

open Angular.Fan (Profile Fine)
open Angular.Fan.Round (Near normalize fine scales)

open Compact (selector)

structure Setup where
  u : ℚ
  pMix : ℚ
  rMix : ℚ
  cot : ℚ
  csc : ℚ
  probe : PointQ
  axial : ℚ
  triangle : Probe

def lowCap (c : ℚ) (v : Fixed) :=
  step c v ^ 4 * ((9/10)*(Logic.M (register v):ℚ)*(selector v.G v.a v.b).val +
    (register v).T - 1/8)

def highCap (c : ℚ) (v : Fixed) :=
  step c v ^ 4 * ((((selector v.G v.a v.b).val:ℚ)+1) * spacing v *
    (Logic.M (register v):ℚ) - (1/20)*(Logic.M (register v):ℚ))

theorem low_time (c : ℚ) : Q encode (lowCap c) :=
  (power (step_time c) 4).mul
    (((((Q.const (9/10)).mul magnitude).mul (from_unary selector_time)).add threshold_time).sub
      (Q.const (1/8)))

theorem high_time (c : ℚ) : Q encode (highCap c) :=
  (power (step_time c) 4).mul
    (((((from_unary selector_time).add (Q.const 1)).mul spacing_time).mul magnitude).sub
      ((Q.const (1/20)).mul magnitude))

def raw (c : ℚ) (v : Fixed) (d : Setup) : Seed (size v) where
  t := step c v
  u := d.u
  rScale := 0
  dScale := 0
  sScale := 0
  cScale := 0
  pMix := d.pMix
  rMix := d.rMix
  cot := d.cot
  csc := d.csc
  probe := d.probe
  lower := lowCap c v
  upper := highCap c v
  axial := d.axial
  item i := ridge c d.triangle ⟨v,i⟩

def build (c : ℚ) (v : Fixed) (d : Setup) :=
  normalize (raw c v d) (digits c v)

structure Quick (d : Fixed → Setup) : Prop where
  u : Q encode (fun v => (d v).u)
  pMix : Q encode (fun v => (d v).pMix)
  rMix : Q encode (fun v => (d v).rMix)
  cot : Q encode (fun v => (d v).cot)
  csc : Q encode (fun v => (d v).csc)
  probe : Vector encode (fun v => (d v).probe)
  axial : Q encode (fun v => (d v).axial)
  triangle : ∀ i, Q encode (fun v => (d v).triangle i)

theorem Quick.seed {d : Fixed → Setup} (f : Quick d) (c : ℚ) :
    SeedFast encode (fun v => build c v (d v)) := by
  obtain ⟨a,b,e,h⟩ := scales (y:=fun v : Fixed => raw c v (d v)) f.u (digits_time c)
  exact ⟨data_time,step_time c,f.u,a,b,e,h,f.pMix,f.rMix,f.cot,f.csc,f.probe,
    low_time c,high_time c,f.axial,ridge_fast (p:=fun v => (d v).triangle) c f.triangle⟩

structure Range (d : Setup) : Prop where
  near : Near d.u
  cot : 0 ≤ d.cot
  csc : 0 < d.csc
  triangle : Triangle d.triangle

theorem Range.fine {d : Setup} (a : Range d) (c : ℚ) (v : Fixed) :
    Fine (build c v d) :=
  Angular.Fan.Round.fine (b:=raw c v d) (by unfold digits demand; omega) a.near

theorem Range.fan {d : Setup} (a : Range d) {c : ℚ} (h : 0 < c) (k : c ≤ 1/4096) (v : Fixed) :
    Profile v (build c v d) :=
  profile h k a.triangle (fun _ => rfl) rfl (a.fine c v).window a.csc a.cot

theorem complete {d : Fixed → Setup} (f : Quick d) (c : ℚ)
    (h : ∀ i : NCLWord.Input,
        Nonempty (Physical (fixed i) (build c (fixed i) (d (fixed i))).planes)) :
    Angular.Goal ∧ Target.Goal :=
  RationalBuild.complete ⟨_,(f.seed c).via fixed transducer,h⟩

end
end Bloom.Plan.EmitPlane.Instrument
