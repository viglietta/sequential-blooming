import Blooming.CornerFinishDirect
import Blooming.PanelAround

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace PostT
open Spatial.Panel (place place_step)
variable {d : Solid n} {i : Fin n} {u : Setting n}

theorem last {a b p : V} (oa : dot a p = 0) (ob : dot b p < 0)
    (adj : 0 < 1+dot a b)
    (fin : dot b (turn (vector a b) 1 p) = 0) (t : Time)
    (hit : dot b (turn (vector a b) t.val p) = 0) : t.val = 1 := by
  let w := vector a b
  have slope : dot b (cross w p) + dot b p < 0 := by
    unfold w
    rw [vector,left_scale,double_cross,dot_right,dot_minus,dot_right,dot_right,
      oa,zero_mul,zero_sub,dot_swap b a]
    have e : (1+dot a b)⁻¹ * -(dot b p*dot a b) + dot b p = dot b p/(1+dot a b) := by
      field_simp
      ring
    rw [e]
    exact div_neg_of_neg_of_pos ob adj
  have eq (v : ℝ) : denom w v * dot b (turn w v p) =
      denom w v * dot b p + 2*v*dot b (cross w p) + 2*v^2*dot b (cross w (cross w p)) := by
    rw [turn,dot_plus,dot_plus,dot_right,dot_right]
    have h := denom_pos w v
    field_simp
  have e : denom w t.val * dot b (turn w t.val p) =
      (1-t.val)^2*dot b p + t.val^2*(denom w 1 * dot b (turn w 1 p)) +
        2*t.val*(1-t.val)*(dot b (cross w p)+dot b p) := by
    rw [eq,eq]
    unfold denom
    ring
  change dot b (turn w 1 p) = 0 at fin
  change dot b (turn w t.val p) = 0 at hit
  rw [hit,fin,mul_zero,mul_zero,mul_zero,add_zero] at e
  rcases t.property.2.eq_or_lt with h|h
  · exact h
  have g : 0 < 1-t.val := sub_pos.mpr h
  have l := t.property.1
  exact False.elim ((add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (by positivity : 0 < (1-t.val)^2) ob)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*t.val*(1-t.val)) slope.le)).ne e.symm)

theorem final_act {p : V} (onF : d.onFace i.succ p)
    (off : (d.hinge i).act 0 p ≠ (d.hinge i).act 1 p)
    (t : Time) (hit : dot (d.plane (d.tree.parent i)) ((d.hinge i).act t.val p) =
      d.offset (d.tree.parent i)) : t.val = 1 := by
  have neg : dot (d.plane (d.tree.parent i)) p < d.offset (d.tree.parent i) := by
    apply lt_of_le_of_ne (onF.1 _)
    intro e
    exact off ((d.fixes i p onF.2 e 0).trans (d.fixes i p onF.2 e 1).symm)
  have a := d.lifts_plane i p onF.2
  rw [Solid.hinge,Hinge.act,dot_plus] at a hit
  simp only [d.parent,add_eq_left] at a hit
  exact last (p:=p-d.pin i) (by rw [dot_minus,onF.2,d.child,sub_self])
    (by rw [dot_minus,d.parent];exact sub_neg.mpr neg) (d.adjacent i) a t hit

def Opened (d : Solid n) (u : Setting n) (f : Fin (n+1)) :=
  ∀ j ∈ d.tree.path f, u j = time.finish

theorem level (d : Solid n) (u : Setting n) (f : Fin (n+1)) (o : Opened d u f) (p : V) :
    dot (d.plane 0) (place d u f p) - d.offset 0 = dot (d.plane f) p - d.offset f := by
  revert o p
  apply d.tree.visit (P:=fun g => Opened d u g → ∀ p, dot (d.plane 0) (place d u g p) -
    d.offset 0 = dot (d.plane g) p - d.offset g)
  · intro _ p
    rw [place,d.tree.root]
    rfl
  intro j ih a p
  have b : Opened d u (d.tree.parent j) := fun k h =>
    a _ (by rw [d.tree.step]; exact List.mem_append_left _ h)
  have c := a j (by rw [d.tree.step];simp)
  rw [place_step,ih b,c]
  have m := dot_turn (d.hinge j).w 1 (d.plane j.succ) (p-d.pin j)
  have h : turn (d.hinge j).w 1 (d.plane j.succ) = d.plane (d.tree.parent j) :=
    normal (d.unit _) (d.unit _) (d.adjacent j)
  rw [h,dot_minus,d.child] at m
  rw [Hinge.act,dot_plus,show (d.hinge j).origin = d.pin j from rfl,d.parent,
    show time.finish.val = 1 from rfl,m]
  abel

theorem endpoint {y z : d.Point} (e : y.face = i.succ) (a : Opened d u (d.tree.parent i))
    (b : Opened d u z.face) (mov : Moves u i y) (t : Time)
    (hit : loc u i y t = d.motion.place u z) :
    place d u (d.tree.parent i) (d.lift i y.p) = place d u z.face z.p := by
  have g (r : Time) :
      loc u i y r = place d u (d.tree.parent i) ((d.hinge i).act r.val y.p) := by
    change d.action.place _ (d.tree.path y.face) _ = _
    rw [e,d.tree.step,Action.append,outside _ _ (d.tree.prior _)]
    change place d u _ (d.action.act i (put u i r i) y.p) = _
    rw [show put u i r i = r by simp [put]]
    rfl
  have off : (d.hinge i).act 0 y.p ≠ (d.hinge i).act 1 y.p := by
    intro h
    apply mov
    rw [g,g,show time.start.val = 0 from rfl,show time.finish.val = 1 from rfl,h]
  change loc u i y t = place d u z.face z.p at hit
  rw [g] at hit
  have h := level d u _ a ((d.hinge i).act t.val y.p)
  rw [hit,level d u _ b,z.mem.2,sub_self] at h
  have k := final_act (e ▸ y.mem) off t (sub_eq_zero.mp h.symm)
  rw [k] at hit
  exact hit

end PostT
end Finish
end
end Bloom.Plan.MeshCert
