import Blooming.Panel
namespace Bloom.Cert.Ref.Panel
open Tangent
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable (x : Point)

private theorem as_dir (a : R3) : Spatial.dir a = (1/Spatial.mag a) • a := rfl

theorem N_eq : U x .C = pt x N := by
  change pt x (unit C.N) = _
  rw [unit_pt,rawC,Spatial.dir_scale (by norm_num : (0:ℝ)<1/4230),N,unit_pt,cross_pt,F,edge,
    unit_pt,unit_pt,as_dir (pt x d0),as_dir (pt x E0),Spatial.left_scale,Spatial.cross_smul,
    Spatial.dir_scale (one_div_pos.mpr (Spatial.mag_pos (positiveF x))),
    Spatial.dir_scale (one_div_pos.mpr (Spatial.mag_pos (positiveE x)))]

theorem perpF : Spatial.dot (U x .C) (pt x F) = 0 := by
  rw [N_eq,N,unit_pt,cross_pt,Spatial.dir,Spatial.dot_left,Spatial.dot_swap,
    Spatial.dot_perp,mul_zero]

theorem perpE : Spatial.dot (U x .C) (pt x edge) = 0 := by
  rw [N_eq,N,unit_pt,cross_pt,Spatial.dir,Spatial.dot_left,Spatial.orthogonal,mul_zero]

theorem parentC : U x .P = Spatial.turn (pt x F) (eval x y) (U x .C) := by
  change pt x (unit (axis F y C.N)) =
    Spatial.turn (pt x F) (eval x y) (pt x (unit C.N))
  rw [unit_pt,unit_pt,axis_pt x (unitF x),Spatial.dir,as_dir (pt x C.N),
    Spatial.turn_smul,Spatial.mag,Spatial.norm (Spatial.cayley ..)]
  rfl

theorem rawChild : U x .c = Spatial.dir (Spatial.cross (pt x edge) (pt x D4)) := by
  change pt x (unit c.N) = _
  rw [unit_pt,rawc,edge,unit_pt,as_dir (pt x E0),Spatial.left_scale,
    Spatial.dir_scale (one_div_pos.mpr (Spatial.mag_pos (positiveE x)))]

theorem perpendicular : Spatial.dot (U x .c) (pt x edge) = 0 := by
  rw [rawChild,Spatial.dir,Spatial.dot_left,Spatial.dot_swap,Spatial.dot_perp,mul_zero]

variable {x} (hx : Brackets bounds x)
include hx

theorem face_sign :
    0 < 1 + Spatial.dot (U x .C) (U x .P) ∧
    0 < 1 + Spatial.dot (U x .c) (U x .C) ∧
    0 < Spatial.dot (pt x edge) (W x .c) ∧
    0 < Spatial.sq (Spatial.cross (pt x edge) (pt x D4)) ∧
    0 < eval x h := by
  have one (a b : Pt) (ok : Expr.positive bounds (1+V.dot a b) = true) :
      0 < 1+Spatial.dot (pt x a) (pt x b) := by
    have e : 0 < ((1:Int):ℝ)+Spatial.dot (pt x a) (pt x b) := Expr.pos realRoot hx ok
    rwa [Int.cast_one] at e
  exact ⟨one (unit C.N) (unit P.N) (by decide +kernel),
    one (unit c.N) (unit C.N) (by decide +kernel),
    Expr.pos realRoot hx (e:=V.dot edge (w .c)) (by decide +kernel),
    Expr.pos realRoot hx (e:=V.dot (V.cross edge D4) (V.cross edge D4)) (by decide +kernel),
    Expr.pos realRoot hx (e:=h) (by decide +kernel)⟩

theorem W_C : W x .C = eval x y • pt x F := by
  rw [w_pt,show parent .C = .P by rfl,parentC]
  apply Spatial.restore_axis (unitC x) (perpF x)
  rw [← parentC];exact (face_sign hx).1.ne'

theorem Kpos : 0 < eval x Kc := by
  have h := (face_sign hx).2.2.1
  change 0 < Spatial.mag (W x .c)
  apply Spatial.mag_pos
  apply (Spatial.nonneg _).lt_of_ne
  intro z
  rw [Spatial.sq_zero z.symm,show Spatial.dot (pt x edge) 0 = 0 by simp [Spatial.dot]] at h
  exact lt_irrefl _ h

theorem W_c : W x .c = eval x Kc • pt x edge := by
  change W x .c = Spatial.mag (W x .c) • _
  have h := (face_sign hx).2.2.1
  rw [w_pt,show parent .c = .C by rfl] at h ⊢
  exact Spatial.along_axis (unitE x) (perpendicular x) (perpE x) h

theorem c_end : Spatial.turn (pt x edge) (eval x Kc)
    (Spatial.dir (Spatial.cross (pt x edge) (pt x D4))) = U x .C := by
  obtain ⟨_,a,_,b,_⟩ := face_sign hx
  have e : Spatial.sq (U x .c) = 1 := by rw [rawChild];exact Spatial.dir_unit b
  have m := Spatial.normal e (unitC x) a
  have w := W_c hx
  rw [w_pt,show parent .c = .C by rfl] at w
  rw [w,Spatial.turn_scale,one_mul,rawChild] at m
  exact m

theorem stop_value :
    eval x stop * eval x Kc = (eval x Kc - eval x h)/(1+eval x Kc*eval x h) := by
  change (eval x Kc - eval x h)/(((1:Int):ℝ)+eval x Kc*eval x h)/eval x Kc * eval x Kc = _
  rw [Int.cast_one,div_mul_cancel₀ _ (Kpos hx).ne']

theorem stopped (v : R3) :
    Spatial.turn (W x .c) (eval x stop) v =
    Spatial.turn (pt x edge) (-eval x h) (Spatial.turn (pt x edge) (eval x Kc) v) := by
  rw [W_c hx,Spatial.turn_scale,stop_value hx]
  have k := Kpos hx
  have b := (face_sign hx).2.2.2.2
  exact Spatial.compose (unitE x) _ _ _ (by positivity)

theorem normal_eq :
    Spatial.turn (W x .C) 1 (Spatial.turn (W x .c) (eval x stop) (U x .c)) =
      pt x normal := by
  rw [W_C hx,Spatial.turn_scale,one_mul,stopped hx,rawChild,c_end hx,N_eq,
    normal,axis_pt x (unitF x),axis_pt x (unitE x)]
  rfl

theorem tip_eq :
    Spatial.turn (W x .C) 1 (Spatial.turn (W x .c) (eval x stop) (relative x 4)) =
      pt x tip := by
  have k := Kpos hx
  obtain ⟨_,_,_,nz,b⟩ := face_sign hx
  rw [W_C hx,Spatial.turn_scale,one_mul,oldD,W_c hx,Spatial.turn_scale,stop_value hx,
    Spatial.full_tip (unitE x) nz (c_end hx) (by positivity),N_eq,
    tip,axis_pt x (unitF x),add_pt,scale_pt,scale_pt,axis_pt x (unitE x),
    dot_eval,norm_eval,cross_pt,dir,cross_pt]
  rfl

end
end Bloom.Cert.Ref.Panel
