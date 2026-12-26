module
public import Blooming.Quadratic

@[expose] public section
namespace Bloom.Spatial
noncomputable section

theorem Sheet.perp {f : Sheet} {p q : V} (hp : f.residual p = 0) :
    dot f.up (q-p) = 0 ↔ f.residual q = 0 := by
  have l : f.len ≠ 0 := by linarith [f.length_ge]
  have e : dot f.up (q-p) = f.len⁻¹ * f.residual q := by
    simp [Sheet.up,Sheet.raw,Sheet.residual,Sheet.atP,dot] at hp ⊢
    linear_combination -f.len⁻¹ * hp
  rw [e,mul_eq_zero,or_iff_right (inv_ne_zero l)]

theorem Bend.flatten {b : Bend} {q : V} (r : b.r = 1)
    (pos : 0 < b.scale) (onPlane : b.child.residual q = 0) :
    b.parent.residual (b.apply q) = 0 := by
  have a : 0 < 1 + dot b.child.up b.parent.up := by
    rw [b.scale_eq] at pos
    exact pos_of_mul_pos_right pos (mul_nonneg (by linarith [b.child.length_ge])
      (by linarith [b.parent.length_ge]))
  have e := dot_turn (vector b.child.up b.parent.up) 1 b.child.up (q-b.pin)
  rw [normal b.child.up_sq b.parent.up_sq a, (Sheet.perp b.fixedC).mpr onPlane] at e
  rw [← Sheet.perp b.fixedP,apply,Hinge.act,hinge,r]
  simp only [add_sub_cancel_left]
  exact e

namespace Guard

theorem shift {a b D k U x y : ℝ}
    (k0 : 0 < k) (ks : k ≤ 1) (u : 0 ≤ U)
    (ha : |a| ≤ k/4) (hb : |b| ≤ k/4) (lo : 1 ≤ D) (hi : D ≤ 3)
    (ex : (D+a*k)*x = U*(k-2*a)) (ey : D*y = -b*(2*U+k*x)) :
    k*U/8 ≤ x ∧ |x| ≤ 2*k*U ∧ |y| ≤ 2*k*U := by
  have c := mul_le_mul_of_nonneg_right ha k0.le
  have t : |a*k| ≤ 1/4 := by rw [abs_mul,abs_of_pos k0];nlinarith
  rw [abs_le] at ha t
  have d : 3/4 ≤ D+a*k := by linarith
  have e : D+a*k ≤ 4 := by linarith
  have z : 0 < D+a*k := by linarith
  have lx : k*U/8 ≤ x := by
    apply le_of_mul_le_mul_left _ z
    rw [ex]
    linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ k*U by positivity),
      mul_le_mul_of_nonneg_left ha.2 u]
  have ux : x ≤ 2*k*U := by
    apply le_of_mul_le_mul_left _ z
    rw [ex]
    linarith [mul_le_mul_of_nonneg_right d (show 0 ≤ k*U by positivity),
      mul_le_mul_of_nonneg_left ha.1 u]
  have x0 : 0 ≤ x := le_trans (by positivity) lx
  have w : |2*U+k*x| ≤ 4*U := by
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_of_le_one_left x0 ks,mul_le_of_le_one_left u ks]
  refine ⟨lx, by rwa [abs_of_nonneg x0], ?_⟩
  apply (le_mul_of_one_le_left (abs_nonneg _) lo).trans
  rw [← abs_of_nonneg (show 0 ≤ D by linarith),← abs_mul,ey,abs_mul,abs_neg]
  apply (mul_le_mul hb w (abs_nonneg _) (by positivity)).trans
  linarith [mul_nonneg k0.le u]

structure Opened (b : Bend) (k : ℝ) : Prop where
  pos : 0 < k
  tiny : k ≤ 1/64
  full : b.r = 1
  slope : b.parent.slope ≤ k/4
  ax : b.child.a = b.parent.a-k
  ay : b.child.b = b.parent.b

variable {b : Bend} {k U : ℝ} {q : V}
theorem offset (g : Opened b k) (h : b.child.residual q = 0)
    (v : b.delta q = -U) (u : 0 ≤ U) :
    let y := b.apply q
    k*U/8 ≤ y.1-q.1 ∧ |y.1-q.1| ≤ 2*k*U ∧ |y.2.1-q.2.1| ≤ 2*k*U := by
  intro y
  have sl := g.slope
  unfold Sheet.slope at sl
  have small : b.Small (1/16) := by
    refine ⟨by norm_num, le_rfl, ?_, g.slope.trans (by linarith [g.tiny])⟩
    rw [Sheet.slope,g.ax,g.ay]
    linarith [abs_sub b.parent.a k,abs_of_pos g.pos,g.tiny]
  obtain ⟨lo,hi⟩ := small.scales
  have pos : 0 < b.scale := by linarith
  have onP : b.parent.residual y = 0 := Bend.flatten g.full pos h
  have gap : b.gap q y = -b.delta y := by
    rw [Bend.gap,h]
    unfold Sheet.residual at onP ⊢
    unfold Bend.delta
    linarith
  have eq : b.delta y = -U-k*(y.1-q.1) := by
    simp only [Bend.delta,Sheet.atP,g.ax,g.ay] at v ⊢
    linarith
  have a := b.exact_equation q pos
  have x : b.scale*(y.1-q.1) = b.r*(b.gap q y * -b.parent.a -
      (b.gap q y+b.sumΔ q y) * -b.child.a) := congrArg Prod.fst a
  have z : b.scale*(y.2.1-q.2.1) = b.r*(b.gap q y * -b.parent.b -
      (b.gap q y+b.sumΔ q y) * -b.child.b) := congrArg (fun p => p.2.1) a
  rw [g.full,gap,Bend.sumΔ,eq,v,g.ax] at x
  rw [g.full,gap,Bend.sumΔ,eq,v,g.ay] at z
  exact shift (a:=b.parent.a) (b:=b.parent.b) g.pos (by linarith [g.tiny]) u
    (by linarith [abs_nonneg b.parent.b]) (by linarith [abs_nonneg b.parent.a])
    lo (by linarith [(abs_le.mp hi).2]) (by linarith only [x]) (by linarith only [z])

end Guard
end
end Bloom.Spatial
end
