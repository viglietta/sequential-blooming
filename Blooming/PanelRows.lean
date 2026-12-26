import Blooming.PanelGauge
import Blooming.PanelJoint

namespace Bloom.Angular.Fan.Gauge
open Spatial Pattern Plan
noncomputable section
variable {n : Nat} {a : Axes} {r : Raw n} {f z : Mesh.Frame n}
  {g : Gauge a} (m : g.Match f z) {κ δ : ℝ}

def endSheet (z : Mesh.Frame n) (k u : ℝ) : Sheet :=
  ⟨(z.roof n).a - k,(z.roof n).b,(z.roof n).h + u⟩

include m
theorem Match.rows (k : Nat) (h : k ≤ n) :
    g.c.read (normal a f k) = g.S • (z.roof k).raw ∧
      constant f k = g.S * (z.roof k).h := by
  induction k with
  | zero => simp [normal,g.height,constant,Mesh.sumTo,Mesh.Frame.roof,Sheet.raw]
  | succ k ih =>
    let i : Fin n := ⟨k,h⟩
    have q : constant f (i.val+1) = constant f i.val + f.β i * (f.slope i * f.start i) :=
      Mesh.increment _ i
    change g.c.read (normal a f (i.val+1)) = g.S • (z.roof (i.val+1)).raw ∧
      constant f (i.val+1) = g.S * (z.roof (i.val+1)).h
    have v := ih (Nat.le_of_succ_le h)
    have e : g.c.read (normal a f i.val) = g.S • (z.roof i.val).raw := v.1
    have b : constant f i.val = g.S * (z.roof i.val).h := v.2
    rw [next,q,z.roof_step,g.c.plus,e,jump,g.c.times,g.c.minus,g.c.times,g.radial,g.depth,b]
    simp only [Mesh.Frame.nextSheet,Sheet.raw,Prod.mk_add_mk,Prod.mk_sub_mk,
      Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · linear_combination -(m.convert i).1
    · linear_combination m.load i
    · ring
    · linear_combination -(m.convert i).2

theorem Match.cap (κ : ℝ) :
    g.c.read (endNormal a f κ) =
      g.S • (endSheet z (κ*g.R/g.S) (κ*830/g.S)).raw ∧
    constant f n + κ * 830 = g.S * (endSheet z (κ*g.R/g.S) (κ*830/g.S)).h := by
  obtain ⟨e,q⟩ := m.rows n le_rfl
  rw [endNormal,g.c.plus,e,g.c.times,g.radial,q]
  have p := g.s
  simp only [Sheet.raw,endSheet,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> field_simp <;> ring

end
end Bloom.Angular.Fan.Gauge
