import Blooming.AngularSmallSeedRange

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

def breakAt (r : Ridge) (x : ℝ) := (x-r.start) * r.slope

structure Ordered (b : Seed n) : Prop where
  mass : ∀ i, 0 < ((b.item i).mass:ℝ)
  slope : ∀ i, (16:ℝ)/100 < (b.item i).slope ∧ ((b.item i).slope:ℝ) < 17/100
  origin : ∀ i, (788:ℝ) < (b.item i).start ∧ ((b.item i).start:ℝ) < 792
  first : ∀ i j, i < j → breakAt (b.item j) 788 < breakAt (b.item i) 788
  last : ∀ i j, i < j → breakAt (b.item j) 832 < breakAt (b.item i) 832

def Ordered.frame (o : Ordered b) : Mesh.Frame n where
  D x i := breakAt (b.item i) x
  β i := (b.item i).mass
  start i := (b.item i).start
  slope i := (b.item i).slope
  pos := o.mass
  inc := o.slope
  band := o.origin
  line _ _ := rfl
  strict r l u i j h := by
    have g := o.first i j h
    have k := o.last i j h
    rcases l.eq_or_lt with e|e
    · rwa [← e]
    have p := mul_le_mul_of_nonneg_left g.le (sub_nonneg.mpr u)
    have q := mul_lt_mul_of_pos_left k (sub_pos.mpr e)
    unfold breakAt at *
    linarith only [p,q]

theorem Window.fit (w : Window b) (o : Ordered b) : Fit b w.axes o.frame :=
  ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

open Compact Compact.Emit
variable (v : Fixed) {u : Seed (Logic.N (register v))}

structure Profile (u : Seed (Logic.N (register v))) : Prop where
  window : Window u
  ordered : Ordered u
  pos : 0 < u.taper
  cot : 0 ≤ u.cot
  scale : Scale.Small (MachineGraph.scaleBudget (register v)) (1/4096) u.t
  widths : ∀ i, ((u.item i).mass:ℝ) ≤ allowance (register v) u.t i

namespace Profile
variable {v} (g : Profile v u)

theorem small :
    g.ordered.frame.Small (sideRatio g.window.axes) (Scale.kappa u.t) := by
  have a := uniform (f:=g.ordered.frame) g.scale le_rfl g.widths
  exact ⟨g.window.ratio.1,g.window.ratio.2,a.pos,a.one,a.budget⟩

theorem localCert : MeshCert.Local g.window.axes u.planes g.ordered.frame
    (sideRatio g.window.axes) (Scale.kappa u.t) :=
  (g.window.fit g.ordered).localCert g.window.sound g.window.positive

theorem seam : MeshCert.Seam g.window.axes u.planes :=
  (g.window.fit g.ordered).seam g.pos g.cot

include g

theorem selector (s : u.planes.Positive) :
    (Spare.weight (register v) (spare v.m v.G.length) : ℝ) *
      (AngleFraction.selectorTangent (register v) s.body)^2 ≤ 1/4 :=
  generated v (g.window.fit g.ordered) s g.scale le_rfl g.widths

theorem cost (s : u.planes.Positive) :
    Realize.budget (data s.signs).body (data s.signs).tail ≤ 113000 * Scale.kappa u.t := by
  have q : Scale.kappa u.t ≤ (u.t:ℝ) := by
    simpa only [pow_one,Scale.kappa] using pow_le_pow_of_le_one g.scale.pos.le
      (g.scale.tiny.trans g.scale.unit) (by decide : 1 ≤ 3)
  exact ((g.window.fit g.ordered).graph g.window.sound g.window.positive).budget
    s.signs g.window.sound g.small (q.trans (g.scale.tiny.trans (by norm_num)))

end Profile
end
end Bloom.Angular.Fan
