import Blooming.Solid

namespace Bloom.Spatial.Corner
noncomputable section
variable {n : Nat} {d : Solid n} {p : V}

theorem plus (a x y : V) : dot a (x+y) = dot a x + dot a y := by
  simp [dot]; ring

theorem mul (a x : V) (t : ℝ) : dot a (t • x) = t * dot a x := by
  simp [dot]; ring

theorem det (a b c u v w : V) :
    dot a (cross b c) * dot u (cross v w) =
      dot a u * (dot b v * dot c w - dot b w * dot c v) -
      dot a v * (dot b u * dot c w - dot b w * dot c u) +
      dot a w * (dot b u * dot c v - dot b v * dot c u) := by
  simp only [dot,cross]; ring

theorem vanish {a b c x : V} (h : dot a (cross b c) ≠ 0)
    (ha : dot a x = 0) (hb : dot b x = 0) (hc : dot c x = 0) : x = 0 := by
  have e : dot a (cross b c) • x =
      dot a x • cross b c + dot b x • cross c a + dot c x • cross a b := by
    ext <;> simp [cross,dot] <;> ring
  rw [ha,hb,hc,zero_smul,zero_smul,zero_smul,add_zero,add_zero] at e
  have z := congrArg (fun v : V => (dot a (cross b c))⁻¹ • v) e
  simpa only [inv_smul_smul₀ h,smul_zero] using z

structure Basis (a b c u v w : V) : Prop where
  au : dot a u < 0
  bv : dot b v < 0
  cw : dot c w < 0
  av : dot a v = 0
  aw : dot a w = 0
  bu : dot b u = 0
  bw : dot b w = 0
  cu : dot c u = 0
  cv : dot c v = 0

namespace Basis
variable {a b c u v w : V} (r : Basis a b c u v w)
include r
theorem full : dot a (cross b c) ≠ 0 := by
  have h := det a b c u v w
  rw [r.av,r.aw,r.bw] at h
  simp only [zero_mul,sub_zero,add_zero] at h
  intro z
  rw [z,zero_mul] at h
  exact (mul_ne_zero r.au.ne (mul_ne_zero r.bv.ne r.cw.ne)) h.symm

theorem expansion (x : V) :
    x = (dot a x / dot a u) • u + (dot b x / dot b v) • v + (dot c x / dot c w) • w := by
  apply sub_eq_zero.mp
  apply vanish r.full
  all_goals
    simp only [Solid.dot_diff,plus,mul,r.av,r.aw,r.bu,r.bw,r.cu,r.cv,
      mul_zero,zero_add,add_zero,div_mul_cancel₀ _ r.au.ne,div_mul_cancel₀ _ r.bv.ne,
      div_mul_cancel₀ _ r.cw.ne,sub_self]

theorem dual {x l : V} (ha : dot a x ≤ 0) (hb : dot b x ≤ 0) (hc : dot c x ≤ 0)
    (hu : dot l u ≤ 0) (hv : dot l v ≤ 0) (hw : dot l w ≤ 0) : dot l x ≤ 0 := by
  rw [r.expansion x,plus,plus,mul,mul,mul]
  exact add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos ha r.au.le) hu)
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos hb r.bv.le) hv))
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos hc r.cw.le) hw)

end Basis

theorem midpoint {x y : V} (ex : d.contains x) (ey : d.contains y)
    (e : x+y = p+p) {i} (h : d.onFace i p) : dot (d.plane i) (x-y) = 0 := by
  have u := congrArg (dot (d.plane i)) e
  rw [plus,plus,h.2] at u
  rw [Solid.dot_diff]
  linarith [ex i,ey i]

theorem extreme {i j k} {u v w : V}
    (r : Basis (d.plane i) (d.plane j) (d.plane k) u v w)
    (a : d.onFace i p) (b : d.onFace j p) (c : d.onFace k p) : d.vertex p := by
  refine ⟨a.1,fun x y ex ey e => sub_eq_zero.mp ?_⟩
  exact vanish r.full (midpoint ex ey e a) (midpoint ex ey e b) (midpoint ex ey e c)

end
end Bloom.Spatial.Corner
