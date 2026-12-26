import Blooming.PanelAxis
import Bloom.CertRetain
namespace Bloom.Cert.Ref.Panel
open Tangent
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {x : Point}
def act (f : Face) (s : X) (p : Pt) : Pt :=
  (Sweep.turn f (some s) ⟨p,none⟩).point
def delta (x : Point) (p : Pt) := pt x p - pt x O

theorem pivot (hx : Brackets bounds x) (f : Face) (h : f = .C ∨ f = .c) :
    Spatial.cross (W x f) (pt x O-pt x (node (anchor f))) = 0 := by
  have ok : Sweep.fixes f (anchor f) = true := by rcases h with rfl|rfl <;> decide
  obtain ⟨a,b⟩ := of_decide_eq_true ok
  have orth (g : Face) (m : anchor f ∈ cycle g) (v : On realRoot x (plane g) O) :
      Spatial.dot (U x g) (pt x O-pt x (node (anchor f))) = 0 := by
    have u := planar realRoot hx m
    change Spatial.dot (pt x (unit (plane g).N)) _ = _
    rw [unit_pt,Spatial.dir,Spatial.dot_left,Spatial.dot_minus,← dot_eval,← dot_eval]
    unfold On at v u
    change eval x (V.dot (plane g).N O) = _ at v
    change eval x (V.dot (plane g).N (node (anchor f))) = _ at u
    rw [v,u,sub_self,mul_zero]
  have c0 : On realRoot x C O := normalize realRoot (on_base realRoot x 3 6 5).2.2
  have lc : On realRoot x (plane f) O ∧ On realRoot x (plane (parent f)) O := by
    rcases h with rfl|rfl
    · exact ⟨c0,rfl⟩
    · exact ⟨(on_base realRoot x 6 4 5).2.2,c0⟩
  rw [w_pt]
  exact Spatial.axis_of_faces (orth _ a lc.1) (orth _ b lc.2)

theorem follows (hx : Brackets bounds x) {f : Face} (h : f = .C ∨ f = .c)
    (s : X) (p : Pt) :
    delta x (act f s p) = Spatial.turn (W x f) (eval x s) (delta x p) := by
  let o := pt x (node (anchor f))
  let r := pt x p
  let a := eval x s • W x f
  change r + (((2:Int):ℝ)/(((1:Int):ℝ)+Spatial.dot a a)) •
    Spatial.cross a ((r-o)+Spatial.cross a (r-o)) - pt x O =
    Spatial.turn (W x f) (eval x s) (r-pt x O)
  rw [Int.cast_ofNat,Int.cast_one]
  have eq := Spatial.original_turn a (r-o)
  have b : r + (2/(1+Spatial.dot a a)) • Spatial.cross a ((r-o)+Spatial.cross a (r-o)) -
      pt x O = Spatial.turn a 1 (r-o) - (pt x O-o) := by
    rw [← eq,show ∀ u : R3, r + u - pt x O = (r-o+u)-(pt x O-o) by
      intro u;ext <;> simp <;> ring]
  rw [b,show Spatial.turn a 1 (r-o) = Spatial.turn (W x f) (eval x s) (r-o) by
    unfold a;rw [Spatial.turn_scale,one_mul]]
  have k : Spatial.turn (W x f) (eval x s) (pt x O-o) = pt x O-o :=
    Spatial.axis _ _ (pivot hx _ h) _
  conv => lhs;rhs;rw [← k]
  rw [Spatial.turn_diff,sub_sub_sub_cancel_right]

theorem deployed_tip (hx : Brackets bounds x) :
    pt x (act .C 1 (act .c stop (node 4))) = pt x tip + pt x O := by
  apply sub_eq_iff_eq_add.mp
  change delta x (act .C 1 (act .c stop (node 4))) = _
  rw [follows hx (.inl rfl),follows hx (.inr rfl),show eval x 1 = 1 from Int.cast_one]
  exact tip_eq hx

end
end Bloom.Cert.Ref.Panel
