import Blooming.CornerFinishPivot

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

def Stays (x : Sample) (σ : Trace.Settings) (j : Flag) (a : Label) (k : Token) :=
  ∀ p : Pose x, Set x σ p → ∀ y : (body x).Point, mark x y = a → ∀ t : Time,
    (body x).world (put (time.rest p) (x.specimen.index j) t) y.face (sample x k) = sample x k

theorem supported (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {k : Token} (e : j ≠ .guard) (ok : except v σ j a m k)
    (fixed : ∀ x, Stays x σ j a k) :
    ∀ᶠ i in ℱ, ∀ p : Pose (X i), Set (X i) σ p → ∀ y : (body (X i)).Point,
      mark (X i) y = a → ∀ t : Time,
      0 < (anchored m (sample (X i) k)).val
          (loc (time.rest p) ((X i).specimen.index j) y t) ∨
        y.p = sample (X i) k ∧
          (anchored m (sample (X i) k)).val
            (loc (time.rest p) ((X i).specimen.index j) y t) = 0 := by
  filter_upwards [except_rows h box e ok] with i w p q y l t
  let o := sample (X i) k
  let L := PointScore (X i) p j y.face (anchored m o) t
  change 0 < L y.p ∨ y.p = o ∧ L y.p = 0
  have eq : L o = 0 := by
    change dot m.w ((body (X i)).world _ _ (sample (X i) k)) - dot m.w (sample (X i) k) = 0
    rw [fixed _ p q y l t,sub_self]
  by_cases z : 0 < L y.p
  · exact .inl z
  have pos := le_of_not_gt z
  have c : y.p = o := by
    have u : Linear L := PointScore.linear ..
    apply unique_min (f:=face y.face) (x:=X i) (by rw [number_face];exact y.mem) u
    intro t' m
    by_cases b : t' = k
    · subst t'
      exact .inr ⟨rfl,by rwa [eq]⟩
    exact .inl (pos.trans_lt (w p q y l t' (l ▸ m) b t))
  exact .inr ⟨c,c ▸ eq⟩

theorem anchored_pair (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {k : Token} (e : j ≠ .guard) {a b : Label}
    (u : except v σ j a m k) (l : except v σ j b m.neg k)
    (fa : ∀ x, Stays x σ j a k) (fb : ∀ x, Stays x σ j b k) :
    ∀ᶠ i in ℱ, Separate (X i) σ j (a,b) := by
  filter_upwards [supported h box e u fa,supported h box e l fb]
    with i r s p hp y z hy hz move still t _ hit
  have f := fa (X i) p hp y hy
  rcases r p hp y hy t with a|⟨q,_⟩
  · rw [hit] at a
    have b := s p hp z hz t
    rw [stationary _ _ still] at b
    have u : anchored m.neg (sample (X i) k) = (anchored m (sample (X i) k)).neg := by
      simp [anchored,Half.neg,dot];ring
    rw [u,Half.opp] at b
    rcases b with c|⟨_,c⟩ <;> linarith
  apply move
  change (body (X i)).world _ y.face y.p = (body (X i)).world _ y.face y.p
  rw [q,f,f]

end Finish
end
end Bloom.Plan.MeshCert
