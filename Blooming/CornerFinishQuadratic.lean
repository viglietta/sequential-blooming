import Blooming.CornerFinishUniform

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

structure Half where
  w : V
  c : ℝ

def Half.val (h : Half) (p : V) := dot h.w p - h.c
def Half.neg (h : Half) : Half := ⟨-h.w,-h.c⟩

theorem Half.opp (h : Half) (p : V) : h.neg.val p = -h.val p := by
  simp [Half.neg,Half.val,dot];ring

def Quad (f : Time → ℝ) := ∃ p q r : ℝ, ∀ t : Time, f t = p+q*t.val+r*t.val^2

theorem scaled (w u y : V) (k : ℝ) :
    Quad (fun t => denom w t.val * (dot u (turn w t.val y) + k)) := by
  refine ⟨dot u y + k,2*dot u (cross w y),
    Spatial.sq w*(dot u y+k)+2*dot u (cross w (cross w y)),fun t => ?_⟩
  dsimp only
  rw [turn,dot_plus,dot_plus,dot_right,dot_right]
  have hd := denom_pos w t.val
  field_simp
  unfold denom
  ring

theorem projected {d : Solid n} (s : Setting n) {i : Fin n} {p : d.Point}
    (h : i ∈ d.tree.path p.face) (m : Half) :
    Quad (fun t => denom (d.hinge i).w t.val * m.val (loc s i p t)) := by
  obtain ⟨y,l⟩ := Plan.inside s i h
  obtain ⟨u,k,e⟩ := affine_path d s (d.tree.path (d.tree.parent i)) m.w
  let o := (d.hinge i).origin
  obtain ⟨a,b,c,r⟩ := scaled (d.hinge i).w u (y-o) (dot u o+k-m.c)
  refine ⟨a,b,c,fun t => ?_⟩
  dsimp only at r ⊢
  rw [← r,l,Half.val,e]
  change _ * (dot u (o+turn _ _ (y-o)) + k - m.c) = _
  rw [dot_plus]
  ring

inductive Piece where | whole | first | last
  deriving DecidableEq, Repr, Fintype

def Piece.left : Piece → Time
  | .last => ⟨1/2,by norm_num⟩
  | _ => time.start
def Piece.right : Piece → Time
  | .first => ⟨1/2,by norm_num⟩
  | _ => time.finish
def Piece.mid (s : Piece) : Time :=
  ⟨(s.left.val+s.right.val)/2,by cases s <;> norm_num [left,right,time,Clock.start,Clock.finish]⟩

def Piece.atTime (s : Piece) (i : Fin 3) : Time :=
  if i = 0 then s.left else if i = 1 then s.mid else s.right

def Piece.contains (s : Piece) (t : Time) := s.left.val ≤ t.val ∧ t.val ≤ s.right.val

theorem Piece.lt (s : Piece) : s.left.val < s.right.val := by
  cases s <;> norm_num [left,right,time,Clock.start,Clock.finish]

def coefficient (i : Fin 3) (u : Fin 3 → ℝ) :=
  if i = 1 then 4*u 1 - u 0 - u 2 else u i

theorem Quad.positive {f : Time → ℝ} (q : Quad f) (s : Piece)
    (p : ∀ i : Fin 3, 0 < coefficient i (fun j => f (s.atTime j))) (t : Time) (u : s.contains t) :
    0 < f t := by
  have a : 0 < f s.left := p 0
  have b : 0 < 4*f s.mid-f s.left-f s.right := p 1
  have c : 0 < f s.right := p 2
  have e : (s.right.val-s.left.val)^2*f t =
      (s.right.val-t.val)^2*f s.left +
      (s.right.val-t.val)*(t.val-s.left.val)*(4*f s.mid-f s.left-f s.right) +
      (t.val-s.left.val)^2*f s.right := by
    obtain ⟨_,_,_,r⟩ := q
    simp only [r,Piece.mid]
    ring
  have l := sub_nonneg.mpr u.1
  have r := sub_nonneg.mpr u.2
  have h := sub_pos.mpr s.lt
  apply pos_of_mul_pos_right (a:=(s.right.val-s.left.val)^2) _ (sq_nonneg _)
  rw [e]
  rcases u.1.eq_or_lt with d|d
  · have := sub_pos.mpr (d.symm.trans_lt s.lt)
    positivity
  have := sub_pos.mpr d
  positivity

end Finish
end
end Bloom.Plan.MeshCert
