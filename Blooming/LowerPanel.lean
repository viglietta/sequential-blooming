import Blooming.PanelLink
import Bloom.TouchFace
namespace Bloom.Cert.Ref.Panel
open Tangent
open Bloom.Spatial (dot sq mag vec)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
variable {x : Point}

theorem plane_eq (hx : Brackets bounds x) {i : Nat} {f : Face} (mem : i ∈ cycle f) :
    dot (pt x (plane f).N) (pt x (node i)) = eval x (plane f).B :=
  planar realRoot hx mem

theorem Efac (x : Point) :
    dot (pt x a.N) (pt x (old 6)) = eval x a.B := by
  change eval x (V.dot a.N (old 6)) = _
  have h : dot (pt x a.N) (pt x (old 0)) = eval x a.B := (on_base realRoot x 1 0 4).2.1
  change dot (pt x a.N) (pt x (old 6)) = _
  rw [←h]
  have m : pt x a.N = ((18000:ℝ) - 18000*eval x u) • ((25:ℝ),(-10:ℝ),(-2:ℝ)) := by
    change Spatial.cross (pt x (old 0)-pt x (old 1)) (pt x (old 4)-pt x (old 1)) = _
    have d := oldD x
    change pt x (old 4)-pt x O = _ at d
    rw [sub_eq_iff_eq_add.mp d]
    ext <;> norm_num [pt,vec,O,old,D4,eval,Expr.point,Expr.eval,Spatial.cross] <;> ring
  rw [m,Spatial.dot_left,Spatial.dot_left]
  congr 1
  norm_num [pt,vec,old,Expr.point,Expr.eval,dot]

def inner := axis F y (axis (unit (old 6 - O)) (-h) (unit C.N))

theorem inner_eq (x : Point) : pt x inner = pt x normal := by
  have w : pt x (unit C.N) = pt x N := N_eq x
  have e : pt x (unit (old 6-O)) = pt x edge := by
    rw [unit_pt,sub_pt,oldE,edge,unit_pt]
  have m : Spatial.sq (pt x (unit (old 6-O))) = 1 := by rw [e,unitE]
  rw [inner,normal,axis_pt x (unitF x),axis_pt x m,w,e,axis_pt x (unitF x),axis_pt x (unitE x)]

theorem Tnormal (x : Point) :
    pt x Ref.T.N = pt x normal + pt x (unit a.N) := by
  change pt x inner + pt x (unit a.N) = _
  rw [inner_eq]

theorem clip (hx : Brackets bounds x) {i : Nat} (aa : i ∈ cycle .a) (tt : i ∈ cycle .T) :
    dot (pt x normal) (relative x i) = 0 := by
  have a1 : dot (pt x a.N) (pt x (node i)) = eval x a.B := plane_eq hx (f:=.a) aa
  have e := Efac x
  have k : dot (pt x (unit a.N)) (pt x (node i)) =
      dot (pt x (unit a.N)) (pt x (old 6)) := by
    rw [unit_pt,Spatial.dir,Spatial.dot_left,Spatial.dot_left,a1,e]
  have t1 : dot (pt x Ref.T.N) (pt x (node i)) = eval x Ref.T.B := plane_eq hx (f:=.T) tt
  have t2 : eval x Ref.T.B = dot (pt x normal) (pt x O) + dot (pt x (unit a.N)) (pt x (old 6)) := by
    change dot (pt x inner) (pt x O) + dot (pt x (unit a.N)) (pt x (old 6)) = _
    rw [inner_eq]
  have s (p q v : R3) : dot (p+q) v = dot p v + dot q v := by simp [dot];ring
  rw [Tnormal,s,k,t2,add_left_inj] at t1
  rw [relative,Spatial.dot_minus,t1,sub_self]

theorem three {a b c p q : R3} (nz : 0 < dot a (Spatial.cross b c) ∨
    0 < -dot a (Spatial.cross b c)) (ha : dot a p = dot a q)
    (hb : dot b p = dot b q) (hc : dot c p = dot c q) : p = q := by
  have v (x : R3) :
      (dot a (Spatial.cross b c)) • x = dot a x • Spatial.cross b c +
        dot b x • Spatial.cross c a + dot c x • Spatial.cross a b := by
    ext <;> simp [dot,Spatial.cross] <;> ring
  have h := v p
  rw [ha,hb,hc,← v q] at h
  have d : dot a (Spatial.cross b c) ≠ 0 := by rcases nz with e|e <;> linarith
  have l := congrArg (fun y : R3 => (dot a (Spatial.cross b c))⁻¹ • y) h
  simpa only [smul_smul, inv_mul_cancel₀ d, one_smul] using l

theorem trim_eq (hx : Brackets bounds x) : relative x 22 = pt x (trim D4) := by
  let v := V.dot normal (D4-E0)
  let t := V.dot normal E0 / v
  have den : eval x v ≠ 0 := by
    have k : 0 < -eval x v := Expr.pos realRoot hx (e:=-(V.dot normal (D4-E0))) (by decide +kernel)
    exact (neg_pos.mp k).ne
  have adj : pt x (trim D4) = pt x E0 - eval x t • (pt x D4-pt x E0) := rfl
  have z : dot (pt x normal) (pt x (trim D4)) = 0 := by
    have vt : eval x t = dot (pt x normal) (pt x E0) / eval x v := rfl
    have vv : dot (pt x normal) (pt x D4-pt x E0) = eval x v := rfl
    rw [adj,Spatial.dot_minus,Spatial.dot_right,vv,vt,div_mul_cancel₀ _ den,sub_self]
  have reg : 0 < -dot (pt x c.N) (Spatial.cross (pt x a.N) (pt x normal)) :=
    Expr.pos realRoot hx (e:=-(V.dot c.N (V.cross a.N normal))) (by decide +kernel)
  have atC := on_base realRoot x 6 4 5
  have ax := on_base realRoot x 1 0 4
  have ok (f : Face) (m : 22 ∈ cycle f)
      (e : dot (pt x (plane f).N) (pt x (old 6)) = eval x (plane f).B)
      (d : dot (pt x (plane f).N) (pt x (old 4)) = eval x (plane f).B) :
      dot (pt x (plane f).N) (relative x 22) = dot (pt x (plane f).N) (pt x (trim D4)) := by
    change dot _ (pt x (node 22)-pt x O) = _
    have dd : pt x (old 4) - pt x O = pt x D4 := oldD x
    rw [adj,← oldE,← dd]
    simp only [Spatial.dot_minus, Spatial.dot_right, plane_eq hx m, e, d]
    ring
  exact three (.inr reg) (ok .c (by decide) atC.1 atC.2.1)
    (ok .a (by decide) (Efac x) ax.2.2)
    ((clip hx (by decide) (by decide)).trans z.symm)

end
end Bloom.Cert.Ref.Panel
