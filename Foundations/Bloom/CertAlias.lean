import Bloom.CertSection

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref
open V

variable (sqrt : Root K) {vals : Param → K}

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem reconstruction (x y z p : V K) :
    scale (dot x (cross y z)) p =
      scale (dot x p) (cross y z) + scale (dot y p) (cross z x) +
      scale (dot z p) (cross x y) := by
  simp only [dot,cross,add_eq,scale,V.mk.injEq]
  grind

theorem unique3 (params : Brackets bounds vals) {x y z : Plane}
    (ok : regular x y z = true) {p q : Pt}
    (h : On sqrt vals x p ∧ On sqrt vals y p ∧ On sqrt vals z p)
    (g : On sqrt vals x q ∧ On sqrt vals y q ∧ On sqrt vals z q) :
    Expr.point sqrt vals p = Expr.point sqrt vals q := by
  let d := dot (Expr.point sqrt vals x.N)
    (cross (Expr.point sqrt vals y.N) (Expr.point sqrt vals z.N))
  have nz : d ≠ 0 := by
    rcases Bool.or_eq_true _ _ |>.mp ok with h | h
    · have hh : 0 < d := Expr.pos sqrt params h
      grind
    · have hh : 0 < -d := Expr.pos sqrt params h
      grind
  have eq : scale d (Expr.point sqrt vals p) = scale d (Expr.point sqrt vals q) := by
    unfold On at h g
    unfold d
    rw [reconstruction,reconstruction,h.1,h.2.1,h.2.2,g.1,g.2.1,g.2.2]
  have e (a : V K) : scale d⁻¹ (scale d a) = a := by
    have i := Field.inv_mul_cancel nz
    cases a
    simp only [scale,← Semiring.mul_assoc,i,Semiring.one_mul]
  exact (e _).symm.trans ((congrArg (scale d⁻¹) eq).trans (e _))

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem central (vals : Param → K) : On sqrt vals C O ∧
    dot (Expr.point sqrt vals C.N) (Expr.point sqrt vals d0) = 0 := by
  refine ⟨normalize sqrt (on_base sqrt vals 3 6 5).2.2,?_⟩
  let p := Expr.point sqrt vals
  let a := Expr.eval sqrt vals (1/(base 3 6 5).N.y)
  let b := cross (p (old 6)-p (old 3)) (p (old 5)-p (old 3))
  have e : dot b (p d0) = 0 := by
    simp only [p,b,d0,old,dot,cross,sub_eq,Expr.point,Expr.eval,Semiring.natCast_eq_ofNat]
    grind
  change dot (scale a b) (p d0) = 0
  have eq (u v : V K) : dot (scale a u) v = a*dot u v := by simp only [dot,scale]; grind
  rw [eq,e,Semiring.mul_zero]

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem axis_orthogonal (vals : Param → K) :
    dot (Expr.point sqrt vals P.N) (Expr.point sqrt vals d0) = 0 := by
  let d := Expr.point sqrt vals d0
  let k := Expr.eval sqrt vals (1/norm d0)
  let v := Expr.point sqrt vals C.N
  let t := Expr.eval sqrt vals (2*y/(1+y*y))
  let u := Expr.point sqrt vals (C.N + scale y (cross F C.N))
  have eq (v u : V K) : dot (v + scale t (cross (scale k d) u)) d = dot v d := by
    simp only [dot,cross,scale,add_eq]
    grind
  change dot (v + scale t (cross (scale k d) u)) d = 0
  rw [eq]
  exact (central sqrt vals).2

private theorem floor_eq (params : Brackets bounds vals) {p : Pt} (h : On sqrt vals H p) :
    (Expr.point sqrt vals p).y = 0 := by
  let pt := Expr.point sqrt vals
  have hx : (pt H.N).x = 0 := by
    change (cross (pt (old 12)-pt (old 9)) (pt (old 11)-pt (old 9))).x = 0
    simp only [pt,old,cross,sub_eq,Expr.point,Expr.eval,Semiring.natCast_eq_ofNat]
    grind
  have hz : (pt H.N).z = 0 := by
    change (cross (pt (old 12)-pt (old 9)) (pt (old 11)-pt (old 9))).z = 0
    simp only [pt,old,cross,sub_eq,Expr.point,Expr.eval,Semiring.natCast_eq_ofNat]
    grind
  have hy : (pt H.N).y ≠ 0 := by
    have pos : 0 < - (pt H.N).y := Expr.pos sqrt params
      (e:= -H.N.y) (by decide +kernel)
    grind
  change dot (pt H.N) (pt p) = dot (pt H.N) (pt (old 9)) at h
  have y0 : (pt (old 9)).y = 0 := by
    change (↑(0:Int):K) = 0
    rw [Ring.intCast_zero]
  rw [dot,dot,hx,hz,y0] at h
  have inv := Field.inv_mul_cancel hy
  change (pt p).y = 0
  grind

private theorem common_axis (params : Brackets bounds vals) {p : Pt}
    (hh : On sqrt vals H p) (hp : On sqrt vals P p) : On sqrt vals C p := by
  let pt := Expr.point sqrt vals
  let u := pt P.N
  let v := pt C.N
  let x := pt p
  let o := pt O
  have ux : u.x ≠ 0 := by
    have sign : 0 < -u.x := Expr.pos sqrt params (e := -P.N.x) (by decide +kernel)
    grind
  have d : pt d0 = ⟨-2,0,15⟩ := by
    simp only [pt,d0,Expr.point,Expr.eval,Semiring.natCast_eq_ofNat,V.mk.injEq]
    grind
  have ud : dot u (pt d0) = 0 := axis_orthogonal sqrt vals
  have vd : dot v (pt d0) = 0 := (central sqrt vals).2
  have uy : dot u x = dot u o := hp
  have y0 : x.y = 0 := floor_eq sqrt params hh
  have oy : o.y = 0 := Ring.intCast_zero
  rw [d] at ud vd
  suffices dot v x = dot v o from this.trans (central sqrt vals).1
  have inv := Field.inv_mul_cancel ux
  simp only [dot] at ud vd uy ⊢
  grind

set_option maxRecDepth 8192 in
theorem collapse (params : Brackets bounds vals) :
    Expr.point sqrt vals (node 16) = Expr.point sqrt vals (node 5) ∧
    Expr.point sqrt vals (node 17) = Expr.point sqrt vals (node 2) := by
  have l := solved sqrt params H P Z (by decide +kernel)
  have r := solved sqrt params H P A (by decide +kernel)
  exact ⟨unique3 sqrt params (x:=C) (y:=P) (z:=Z) (by decide +kernel)
      (solved sqrt params C P Z (by decide +kernel))
      ⟨common_axis sqrt params l.1 l.2.1,l.2⟩,
    unique3 sqrt params (x:=C) (y:=P) (z:=A) (by decide +kernel)
      (solved sqrt params C P A (by decide +kernel))
      ⟨common_axis sqrt params r.1 r.2.1,r.2⟩⟩

end Ref
end Bloom.Cert
