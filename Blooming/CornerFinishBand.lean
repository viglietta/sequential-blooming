import Blooming.CornerFinishDirect
import Blooming.CornerFinishTest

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

structure Band where
  major : List Label
  minor : List Label
  strip : Piece
  cut : Code.Cut

def Band.passed (u : Band) (σ : Trace.Settings) (j : Flag) :=
  u.major.all (Code.check u.cut σ j u.strip) &&
  u.minor.all (Code.check u.cut.opposite σ j u.strip)

def Band.real (u : Band) (x : Sample) (σ : Trace.Settings) (j : Flag) :=
  (∀ b ∈ u.major, Turn x σ j b u.strip u.cut.real) ∧
  (∀ b ∈ u.minor, Turn x σ j b u.strip u.cut.real.neg)

theorem Band.transfer (u : Band) (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (e : j ≠ .guard) (g : u.passed σ j = true) :
    ∀ᶠ i in ℱ, u.real (X i) σ j := by
  rw [passed,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at g
  apply Eventually.and
  · exact Realize.members u.major _ (fun _ m => valid h box e (Code.pass box (g.1 _ m)))
  apply Realize.members
  intro b t
  rw [← Code.Cut.neg]
  exact valid h box e (Code.pass box (g.2 b t))

abbrev Key := Label × Label

def Band.covers (u : Band) (p : Key) (s : Piece) :=
  decide (u.strip = s ∧ p.1 ∈ u.major ∧ p.2 ∈ u.minor)

def settled (l : List Band) (p : Key) :=
  let ok := fun s => l.any fun u => u.covers p s
  ok .whole || (ok .first && ok .last)

def Separate (x : Sample) (σ : Trace.Settings) (j : Flag) (k : Key) :=
  ∀ p : Pose x, Set x σ p → ∀ y z : (body x).Point, mark x y = k.1 → mark x z = k.2 →
    Moves (time.rest p) (x.specimen.index j) y →
    x.specimen.index j ∉ (body x).tree.path z.face →
    ∀ t : Time, 0 < t.val →
      loc (time.rest p) (x.specimen.index j) y t ≠ (body x).motion.place (time.rest p) z

theorem solved {l : List Band} {k : Key} (h : ∀ u ∈ l, u.real x σ j)
    (e : settled l k = true) : Separate x σ j k := by
  intro p q y z hy hz _ still t _ hit
  have run (s : Piece) (r : (l.any fun u => u.covers k s) = true) (b : s.contains t) :
      False := by
    obtain ⟨u,m,c⟩ := List.any_eq_true.mp r
    rw [Band.covers,decide_eq_true_eq] at c
    obtain ⟨rfl,d,f⟩ := c
    have hi := (h u m).1 _ d p q y hy t b
    have lo := (h u m).2 _ f p q z hz t b
    rw [hit] at hi
    rw [stationary _ _ still,Half.opp] at lo
    exact (neg_pos.mp lo).not_ge hi.le
  simp only [settled,Bool.or_eq_true,Bool.and_eq_true] at e
  rcases e with g|⟨g,k⟩
  · exact run .whole g t.property
  rcases le_total t.val (1/2) with q|q
  · exact run .first g ⟨t.property.1,q⟩
  exact run .last k ⟨q,t.property.2⟩

def immediate (j : Flag) (k : Key) :=
  decide (j ≠ .Q ∧ parentFlag j ≠ some .Q ∧ k.1 = some j ∧ k.2 = parentFlag j)

theorem automatic {k : Key} (e : j ≠ .guard) (b : immediate j k = true) :
    Separate x σ j k := by
  intro p _ y z hy hz move _ t pos
  rw [immediate,decide_eq_true_eq] at b
  obtain ⟨u,q,a,f⟩ := b
  have m : y.face = (x.specimen.index j).succ := eq_face j u (hy.trans a)
  have n : z.face = (body x).tree.parent (x.specimen.index j) := by
    erw [x.valid.table.fixed,Data.index,Pattern.tree_parent,Pattern.parent,ite_eq_right e]
    exact eq_parent _ q (hz.trans f)
  exact direct _ m n move t pos

end Finish
end
end Bloom.Plan.MeshCert
