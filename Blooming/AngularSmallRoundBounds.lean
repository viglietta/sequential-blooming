import Blooming.AngularSmallRoundAlign

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Compact.Emit Angular.Fan Angular.Fan.Round
noncomputable section

theorem fill_check {d : Setup} {x : ℚ} (z : 46/100 ≤ (x:ℝ) ∧ (x:ℝ) ≤ 51/100) :
    0 < (fill d x).cot ∧ ((fill d x).cot:ℝ) ≤ 9/10 ∧
    0 < (fill d x).csc ∧ ((fill d x).csc:ℝ) ≤ 2 := check z

variable {d : Setup} {h : ℚ}

theorem align_check (c : ℚ) (v : Fixed) (e : Near d.u) (a : Angle h) :
    let x := align c v d h
    0 < x.cot ∧ (x.cot:ℝ) ≤ 9/10 ∧ 0 < x.csc ∧ (x.csc:ℝ) ≤ 2 :=
  fill_check (d:=d) (half_bounds (strong (b:=raw c v d) (p:=digits c v)
    (by unfold digits demand;omega) e) a)

theorem fill_range {x : ℚ} (e : Near d.u) (t : Triangle d.triangle)
    (z : 46/100 ≤ (x:ℝ) ∧ (x:ℝ) ≤ 51/100) : Range (fill d x) :=
  ⟨e,(check z).1.le,(check z).2.2.1,t⟩

theorem align_range (c : ℚ) (v : Fixed) (e : Near d.u) (a : Angle h)
    (t : Triangle d.triangle) : Range (align c v d h) := by
  exact fill_range (d:=d) e t (half_bounds (strong (b:=raw c v d) (p:=digits c v)
    (by unfold digits demand;omega) e) a)

theorem taper {c : ℚ} (pos : 0 < c) (k : c ≤ 1/4096) (v : Fixed)
    (b : (d.csc:ℝ) ≤ 2) :
    ((build c v d).taper:ℝ) ≤ 1/100 := by
  have z := small pos (k.trans (by norm_num)) v
  have lim : (step c v:ℝ) ≤ 1/4096 :=
    z.tiny.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr k)
  have l := pow_le_pow_left₀ z.pos.le lim 6
  change (((step c v*step c v*step c v)*(step c v*step c v*step c v)*d.csc:ℚ):ℝ) ≤ 1/100
  push_cast
  have g := mul_le_mul_of_nonneg_left b (pow_nonneg z.pos.le 6)
  linarith only [l,g]

theorem fill_taper {c : ℚ} (pos : 0 < c) (k : c ≤ 1/4096) (v : Fixed)
    {x : ℚ} (z : 46/100 ≤ (x:ℝ) ∧ (x:ℝ) ≤ 51/100) :
    let y := build c v (fill d x)
    (y.taper:ℝ) ≤ 1/100 ∧ (y.cot:ℝ) ≤ 9/10 :=
  ⟨taper (d:=fill d x) pos k v (check z).2.2.2,(check z).2.1⟩

theorem align_taper {c : ℚ} (pos : 0 < c) (k : c ≤ 1/4096) (v : Fixed)
    (e : Near d.u) (a : Angle h) :
    let y := build c v (align c v d h)
    (y.taper:ℝ) ≤ 1/100 ∧ (y.cot:ℝ) ≤ 9/10 :=
  fill_taper (d:=d) pos k v (half_bounds (strong (b:=raw c v d) (p:=digits c v)
    (by unfold digits demand;omega) e) a)

end
end Bloom.Plan.EmitPlane.Instrument
