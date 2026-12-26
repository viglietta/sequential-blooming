import Blooming.CornerFinishCode
import Blooming.CornerFinishExpose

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
open Cert.Ref.Tangent (edge)
open Code (source rotate)
def atEnd (v : PhysicalTest.Point) (k : Token) :=
  reference v (fun _ => 1) .T (target v k)

def foot : List Token := [.inl 14,.inl 26,.inl 27,.inl 28,.inl 29]
def top : List Token := [.inl 6,.inl 22,.inl 23]

theorem foot_bound (k : Fin 30) (e : Pattern.label (n:=n) .Q ∈ corners (core n k)) :
    (.inl k : Token) ∈ foot := by
  by_cases h : 28 ≤ k.val
  · have b : k = 28 ∨ k = 29 := by omega
    rcases b with rfl|rfl <;> decide
  have z : core n k = core n ⟨k.val%30,Nat.mod_lt _ (by decide)⟩ :=
    congrArg (core n) (Fin.ext (Nat.mod_eq_of_lt k.isLt).symm)
  rw [z,Realize.lift_record n _ (by omega)] at e
  obtain ⟨g,b,u⟩ := List.mem_map.mp e
  have a : g = some .Q := by
    rcases g with _|j
    · cases u
    exact congrArg some (Sum.inl.inj (Option.some.inj u))
  subst g
  exact (show ∀ j : Fin 30, j.val < 28 → some Flag.Q ∈ Realize.record 1 j.val →
    (.inl j : Token) ∈ foot from by decide +kernel) k (by omega) b

theorem top_bound {k : Token} (e : some Flag.T ∈ rows k) : k ∈ top := by
  rcases k with k|g
  · exact (show ∀ j : Fin 30, some Flag.T ∈ rows (.inl j) → (.inl j : Token) ∈ top
      from by decide +kernel) k e
  exact False.elim ((by decide : some Flag.T ∉ [some Flag.C,some Flag.Q]) e)

theorem eval_high (box : Cert.Brackets bounds v) (p : Cert.Ref.Pt)
    (h : Cert.Expr.positive bounds (Cert.V.dot edge p - 860) = true) :
    860 < dot (arm v) (pt v p) := by
  have b : 0 < dot (arm v) (pt v p) - ((860:Int):ℝ) := Cert.Expr.pos Cert.realRoot box h
  rw [Int.cast_ofNat] at b
  exact sub_pos.mp b

theorem eval_low (box : Cert.Brackets bounds v) (p : Cert.Ref.Pt)
    (h : Cert.Expr.positive bounds (-Cert.V.dot (Cert.Ref.unit Cert.Ref.c.N) p) = true) :
    dot (U v .c) (pt v p) < 0 :=
  neg_pos.mp (Cert.Expr.pos Cert.realRoot box h)

theorem atEnd_eval (v : PhysicalTest.Point) (k : Token) :
    pt v (rotate .T 1 (source k)) = atEnd v k := by
  rw [Code.apply_rotate v (fun _ => 1) .T 1 _ (by norm_num [eval,Cert.Expr.eval]),
    Code.pt_source]
  rfl

def high (k : Token) :=
  Cert.Expr.positive bounds (Cert.V.dot edge (rotate .T 1 (source k)) - 860)
def low (k : Token) :=
  Cert.Expr.positive bounds (-Cert.V.dot (Cert.Ref.unit Cert.Ref.c.N) (rotate .T 1 (source k)))
def within (k : Token) := Cert.Expr.positive bounds (860 - Cert.V.dot edge (source k))

theorem signs : top.all high = true ∧ low (.inl 22) = true ∧
    foot.all within = true ∧
    (∀ a b c : Bool, within (.inr ⟨a,b,c⟩) = true) := by
  decide +kernel

attribute [local irreducible] Code.rotate atEnd Cert.Expr.positive
set_option maxHeartbeats 350000
theorem land (box : Cert.Brackets bounds v) {k : Token} (e : k ∈ top) :
    860 < dot (arm v) (atEnd v k) := by
  rw [←atEnd_eval]
  have t : high k = true := List.all_eq_true.mp signs.1 k e
  unfold high at t
  generalize rotate .T 1 (source k) = p at t ⊢
  exact eval_high box p t

theorem below (box : Cert.Brackets bounds v) {k : Token} (h : low k = true) :
    dot (U v .c) (atEnd v k) < 0 := by
  rw [←atEnd_eval]
  unfold low at h
  generalize rotate .T 1 (source k) = p at h ⊢
  exact eval_low box p h

theorem beneath (box : Cert.Brackets bounds v) :
    dot (U v .c) (atEnd v (.inl 22)) < 0 := below (k:=.inl 22) box signs.2.1

theorem short (box : Cert.Brackets bounds v) {k : Token}
    (e : k ∈ foot ∨ ∃ g, k = .inr g) : dot (arm v) (target v k) < 860 := by
  have a : within k = true := by
    rcases e with e|⟨⟨r,d,h⟩,rfl⟩
    · exact List.all_eq_true.mp signs.2.2.1 k e
    exact signs.2.2.2 r d h
  unfold within at a
  have b : 0 < ((860:Int):ℝ) - dot (arm v) (pt v (source k)) :=
    Cert.Expr.pos Cert.realRoot box a
  rw [Code.pt_source,Int.cast_ofNat] at b
  exact sub_pos.mp b

end PostT
end Finish
end
end Bloom.Plan.MeshCert
