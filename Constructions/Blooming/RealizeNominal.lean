import Blooming.RealizeTable

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Cert.Ref
open Cert.Ref.Panel (pt W eval delta relative)
open Spatial (Hinge turn)
open PhysicalTest (Point)

def refHinge (v : Point) (f : Face) : Hinge :=
  ⟨relative v (anchor f),W v f⟩

def refTime (v : Point) (st : Cert.Ref.Pose) (f : Face) : ℝ :=
  match st f with
  | none => 0
  | some a => eval v a

def refAct (v : Point) (st : Cert.Ref.Pose) (f : Face) : Spatial.V → Spatial.V :=
  (refHinge v f).act (refTime v st f)

def event (st : Cert.Ref.Pose) (a : Pt) (f : Face) :=
  match st f with
  | none => a
  | some t => let o := node (anchor f)
              o + spin (Cert.V.scale t (w f)) (a-o)

theorem apply_event (v : Point) (st : Cert.Ref.Pose) (a : Pt) (f : Face) :
    delta v (event st a f) = refAct v st f (delta v a) := by
  rw [event,refAct,refTime]
  cases e : st f with
  | none => exact (Hinge.initial ..).symm
  | some p =>
    let o := pt v (node (anchor f))
    let u := eval v p • W v f
    let d := pt v a - o
    change o + (d + (((2:Int):ℝ)/(((1:Int):ℝ)+Spatial.dot u u)) •
      Spatial.cross u (d+Spatial.cross u d)) - pt v O =
      (o - pt v O) + turn (W v f) (eval v p) ((pt v a-pt v O)-(o-pt v O))
    rw [Int.cast_ofNat,Int.cast_one,Spatial.original_turn,sub_sub_sub_cancel_right,
      add_sub_right_comm,show turn u 1 d = turn (W v f) (eval v p) d by
        unfold u;rw [Spatial.turn_scale,one_mul]]

theorem placement (v : Point) (st : Cert.Ref.Pose) (f : Face) (k : Nat) :
    delta v (place st f k) =
      (path f).reverse.foldr (refAct v st) (relative v k) := by
  have a (l : List Face) (p : Pt) :
      delta v (l.foldl (event st) p) = l.reverse.foldr (refAct v st) (delta v p) := by
    induction l generalizing p with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldl_cons,ih,List.reverse_cons,List.foldr_append,List.foldr_cons,
        List.foldr_nil,apply_event]
  exact a (path f) (node k)

def axisLimit (v : Point) (j : Flag) :=
  if j = .R then (0:Spatial.V) else W v (oldFace j)

def pinLimit (v : Point) (j : Flag) :=
  if j = .R then relative v 17 else relative v (pivot j)

def nominal (v : Point) (j : Flag) : Hinge := ⟨pinLimit v j,axisLimit v j⟩

def fold (v : Point) (z : Flag → ℝ) (j : Flag) := (nominal v j).act (z j)

theorem erase (v : Point) (z : Flag → ℝ) (p : Spatial.V) : fold v z .R p = p := by
  change pinLimit v .R + turn 0 (z .R) (p-pinLimit v .R) = _
  rw [Spatial.axis _ _ (by simp [Spatial.cross]),add_sub_cancel]

theorem replace_path {v : Point} {st : Cert.Ref.Pose} {z : Flag → ℝ}
    (l : List Flag) (p : Spatial.V)
    (h : ∀ j ∈ l, j ≠ .R → z j = refTime v st (oldFace j)) :
    l.foldr (fold v z) p = (reducePath l).foldr (refAct v st) p := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons,ih (fun k m => h k (List.mem_cons_of_mem _ m))]
    by_cases e : j = .R
    · subst j;rw [erase];simp [reducePath]
    · simp only [reducePath,List.filter_cons,bne_iff_ne,ite_eq_left e,List.map_cons,
        List.foldr_cons,fold,nominal,pinLimit,axisLimit,pivot,ite_eq_right e,
        h j List.mem_cons_self e,refAct,refHinge]

end
end Bloom.Realize
