import Blooming.CornerApproachFirst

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

namespace Transit

abbrev idxB (x : Sample) := x.specimen.index .B

theorem child {k : Flag} (e : k = .b ∨ k = .E) (small : ClearBottom x k)
    {p : ClockAt x} (s : Fixed x LargeB.state p) {y : (body x).Point}
    (u : mark x y = some k) : Lifted x p .B y := by
  have l : k ≠ .Q := by rcases e with rfl|rfl <;> decide
  have g : k ≠ .guard := by rcases e with rfl|rfl <;> decide
  let i := x.specimen.index k
  have f : y.face = i.succ := eq_face k l u
  have m : (body x).onFace i.succ y.p := f ▸ y.mem
  have parent : (body x).tree.parent i = (idxB x).succ := by
    unfold i
    erw [x.valid.table.fixed,Data.index,tree_parent]
    rcases e with rfl|rfl <;> rfl
  have base : (body x).tree.parent (idxB x) = number (n:=N x) Pattern.H := by
    erw [x.valid.table.fixed,idxB,Data.index,tree_parent]
    rfl
  have r := (body x).lifts_plane i y.p m.2
  rw [parent] at r
  refine ⟨(body x).lift i y.p,r,?_,?_⟩
  · have sign : dot ((body x).plane ((body x).tree.parent (idxB x)))
        ((body x).plane i.succ + (body x).plane ((body x).tree.parent i)) < 0 := by
      rw [base,(Start.base x).1,parent]
      exact small
    have a := div_nonneg (sub_nonneg.mpr (m.1 ((body x).tree.parent i)))
      ((body x).adjacent i).le
    erw [Solid.chord (i:=i) m,dot_plus,dot_right]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos a sign.le)).trans (m.1 _)
  intro t
  have b : fixedRoute k = [.B,k] := by rcases e with rfl|rfl <;> rfl
  have v : pulse LargeB.state .B t.val k = 1 := by rcases e with rfl|rfl <;> rfl
  refine (move s k l g u .B t).trans ?_
  simp only [Data.follow,b,List.foldr_cons,List.foldr_nil,Data.actual,v]
  rfl

theorem fourth (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Away (X i) LargeB.state .B := by
  filter_upwards [above h box,
    Realize.members LargeB.hints (fun u i => real u (X i) LargeB.state .B)
      (fun u z => transfer u h box (by decide) (LargeB.verified u z))] with i q b
  apply account (by decide) b (by decide +kernel)
  intro p hp y u
  have a : mark (X i) y = some .B ∨ mark (X i) y = some .b ∨ mark (X i) y = some .E :=
    (show ∀ k ∈ labels, Flag.B ∈ steps k → k = some .B ∨ k = some .b ∨ k = some .E from
      by decide +kernel) _ (all_marks _ y) u
  rcases a with a|a|a
  · exact ready hp (by decide) (by decide) a (.inl rfl)
  · exact child (.inl rfl) q.1 hp a
  exact child (.inr rfl) q.2 hp a

end Transit
end Finish
end
end Bloom.Plan.MeshCert
