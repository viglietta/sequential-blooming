import Blooming.FlatMinimum
import Blooming.CornerFinishGrid
import Blooming.CornerFinishRoutes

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

abbrev Token := Sum (Fin 30) Grid

def rows : Token → List Label
  | .inl k => (corners (core 0 k)).map kind
  | .inr _ => [some .C, some .Q]

def sample (x : Sample) : Token → V
  | .inl k => x.ptAt k.val
  | .inr g => point x g

def target (v : PhysicalTest.Point) : Token → V
  | .inl k => dest v k.val
  | .inr g => boxPt v g

theorem sample_limit (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) (k : Token) :
    Tendsto (fun i => sample (X i) k) ℱ (𝓝 (target v k)) := by
  rcases k with k|g
  · exact old_limit h box k
  exact grid_limit h box g

theorem data (m : Nat) (h : m ≤ n) : kind (Pattern.F m h) = some .Q := by
  cases m <;> rfl

theorem identified (n : Nat) (k : Fin 30) :
    (corners (core n k)).map kind = rows (.inl k) := by
  fin_cases k <;> first | rfl | exact congrArg (fun i => [some Flag.C,some Flag.Q,i]) (data n le_rfl)

theorem row_entry (x : Sample) (f : Pattern.Face (N x)) (u : V) (b : Triple (N x))
    (m : b ∈ vertices (N x)) (e : f ∈ corners b) :
    ∃ k : Token, kind f ∈ rows k ∧ dot u (sample x k) ≤ dot u (x.valid.table.atPoint b) := by
  have initial (k : Fin 30) (h : b = core (N x) k) :
      ∃ k : Token, kind f ∈ rows k ∧ dot u (sample x k) ≤ dot u (x.valid.table.atPoint b) := by
    subst b
    refine ⟨.inl k,?_,?_⟩
    · rw [← identified (N x)]
      exact List.mem_map.mpr ⟨f,e,rfl⟩
    change dot u (x.valid.table.atPoint (core (N x) ⟨k.val%30,_⟩)) ≤ _
    simp only [Nat.mod_eq_of_lt k.isLt]
    exact le_rfl
  rcases divide m with ⟨j,t⟩|⟨j,t⟩
  · exact initial ⟨j.val,by omega⟩ t
  cases j with
  | cap => exact initial 29 t
  | strip i a =>
    subst b
    obtain ⟨g,q⟩ := grid x i a u
    refine ⟨.inr g,?_,q⟩
    obtain ⟨c,rfl⟩ := (New.strip i a).local_only e
    cases c with
    | side => exact List.mem_cons_self
    | endPlane => exact (by change some Flag.Q ∈ [some Flag.C,some Flag.Q]; decide)
    | data j => rw [name,data]; simp [rows]

theorem bound {f : Pattern.Face (N x)} {p : V} (t : (body x).onFace (number f) p)
    {L : V → ℝ} (lin : ∃ u : V, ∃ c : ℝ, ∀ y, L y = dot u y + c)
    {strict : Bool} (h : ∀ k, kind f ∈ rows k → pass strict (L (sample x k))) :
    pass strict (L p) := by
  apply x.valid.signs.from_corners t lin
  intro b m e
  obtain ⟨u,c,v⟩ := lin
  obtain ⟨k,r,z⟩ := row_entry x f u b m e
  apply (h k r).monotone
  rw [v,v]
  exact add_le_add_left z _

end Finish
end
end Bloom.Plan.MeshCert
