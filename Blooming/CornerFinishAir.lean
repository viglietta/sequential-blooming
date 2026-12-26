import Blooming.CornerFinishRest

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

namespace PostA

def upper : Code.Cut := ⟨0,1,0,0⟩
def away : Band :=
  ⟨[some .a],[none,some .B],.last,⟨-100,100,8,14302⟩⟩

def high : Bool :=
  Code.tokens.all fun k => if some .a ∈ rows k then
    [1,2].all fun i => Cert.Expr.positive bounds (Code.triangle upper state .A .first (some .a) k i)
    else true

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem signed : high = true ∧ away.passed state .A = true := by decide +kernel

theorem positive (box : Cert.Brackets bounds v) (r : Fin 3) (e : r = 1 ∨ r = 2) :
    ∀ k, some .a ∈ rows k →
    0 < evaluate upper.real .first r (Spatial.sq (gear v .A))
      (fun t => trace v (pulseAt state .A .first t) (some .a) (target v k)) := by
  intro k hk
  obtain ⟨z,m,t,f⟩ : ∃ z ∈ Code.tokens, rows z = rows k ∧ target v z = target v k := by
    rcases k with k|⟨b,d,h⟩
    · exact ⟨.inl k,by simp [Code.tokens],rfl,rfl⟩
    exact ⟨.inr ⟨b,d,false⟩,by cases b <;> cases d <;> decide,rfl,rfl⟩
  have u := List.all_eq_true.mp signed.1 z m
  rw [ite_eq_left (t.symm ▸ hk)] at u
  rw [← f,← Code.eval_triangle]
  exact Cert.Expr.pos Cert.realRoot box (List.all_eq_true.mp u r (by rcases e with rfl|rfl <;> decide))

end PostA
end Finish
end
end Bloom.Plan.MeshCert
