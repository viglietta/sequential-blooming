import Blooming.CornerFinishBand
import Blooming.Route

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

def labels : List Label :=
  [none,some .A,some .a,some .B,some .b,some .P,some .C,some .D,
    some .d,some .E,some .G,some .Z,some .T,some .R,some .V,some .Q]

theorem all_marks (x : Sample) (p : (body x).Point) : mark x p ∈ labels := by
  unfold mark
  generalize face (n:=N x) p.face = f
  rcases f with _|⟨g|i⟩
  · simp [kind,labels]
  · cases g <;> simp [kind,labels]
  · simp [kind,labels]

def residual (l : List Band) (j : Flag) : List Key :=
  (labels.product labels).filter fun k => decide (j ∈ steps k.1 ∧ j ∉ steps k.2) &&
    !immediate j k && !settled l k

def Obligations (l : List Band) (x : Sample) (σ : Trace.Settings) (j : Flag) :=
  ∀ k ∈ residual l j, Separate x σ j k

def Clear (x : Sample) (σ : Trace.Settings) (j : Flag) :=
  ∀ p : Pose x, Set x σ p → (body x).motion.Strict p (x.specimen.index j)

theorem status (x : Sample) {p : Pose x} (q : Set x σ p) (j : Flag) :
    p (x.specimen.index j) = σ j := congrFun q j

theorem reflected (x : Sample) (p : (body x).Point) (e : j ≠ .guard) :
    x.specimen.index j ∈ (body x).tree.path p.face ↔ j ∈ steps (mark x p) := by
  have a := exposed x.specimen (face p.face) j e
  erw [number_face] at a
  exact a

theorem complete {l : List Band} (h : ∀ u ∈ l, u.real x σ j)
    (e : j ≠ .guard) (f : σ j = false) (rem : Obligations l x σ j) :
    Clear x σ j := by
  intro p q
  apply Solid.full_increase ((status x q j).trans f)
  apply (split_time _ _).mpr
  intro t pos _ y z move still hit
  let key := (mark x y,mark x z)
  have a : j ∈ steps key.1 := by
    apply (reflected x y e).mp
    by_contra h
    exact move ((stationary _ _ h _).trans (stationary _ _ h _).symm)
  have b : j ∉ steps key.2 := fun m => still ((reflected x z e).mpr m)
  have k : Separate x σ j key := by
    by_cases d : immediate j key = true
    · exact automatic e d
    by_cases u : settled l key = true
    · exact solved h u
    apply rem
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨all_marks x y,all_marks x z⟩,?_⟩
    simp [a,b,d,u]
  exact k p q y z rfl rfl move still t pos hit

theorem discharge (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {l : List Band} (ok : ∀ u ∈ l, u.passed σ j = true)
    (e : j ≠ .guard) (f : σ j = false) :
    ∀ᶠ i in ℱ, Obligations l (X i) σ j → Clear (X i) σ j := by
  filter_upwards [Realize.members l (fun u i => u.real (X i) σ j)
    (fun u t => u.transfer h box e (ok u t))] with i h
  exact complete h e f

abbrev RegisterState {n : Nat} {B : Type} (_ : Logic.Test n B) := Logic.State n B

theorem Clear.bits (u : Clear x σ j) (w : RegisterState (register x.input)) :
    (body x).motion.Strict (Route.set (register x.input) σ w) (x.specimen.index j) := by
  apply u
  funext k
  exact Pattern.write_flag _ _ _

end Finish
end
end Bloom.Plan.MeshCert
