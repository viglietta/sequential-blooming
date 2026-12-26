import Blooming.CornerFinishScores
import Blooming.OpeningPlane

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

def gear (v : PhysicalTest.Point) (j : Flag) :=
  if j = .V ∨ j = .Q then scalar j v • arm v else axisLimit v j

theorem gear_limit (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (e : j ≠ .guard) :
    Tendsto (fun i => Spatial.sq (((F X i).body.hinge ((F X i).index j)).w)) ℱ
      (𝓝 (Spatial.sq (gear v j))) := by
  have p : Tendsto (fun i => ((F X i).body.hinge ((F X i).index j)).w) ℱ
      (𝓝 (gear v j)) := by
    unfold gear
    split
    next r => exact (full h box).hinges _ r
    next r =>
      by_cases d : special j
      · exact cap_axis h box d
      exact (full h box).fixed.axes j (by cases j <;> simp_all [special,used])
  exact tend_dot p p

def pulseAt (σ : Trace.Settings) (j : Flag) (s : Piece) (r : Fin 3) :=
  pulse σ j (s.atTime r).val

abbrev Pose (x : Sample) := Bloom.Pose (N x+16)
def Set (x : Sample) (σ : Trace.Settings) (p : Pose x) := x.specimen.setting p = σ
def mark (x : Sample) (y : (body x).Point) := kind (face (n:=N x) y.face)

theorem clocked {d : Data} {p : Bloom.Pose (d.n+16)} (q : d.setting p = σ)
    (j : Flag) (t : Time) :
    Shows d (pulse σ j t.val) (put (time.rest p) (d.index j) t) := by
  subst σ
  intro k
  by_cases e : k = j
  · simp [put,e,pulse]
  have a : d.index k ≠ d.index j := by simp [Data.index,e]
  cases r : p (d.index k) <;> simp [put,a,pulse,e,Clock.rest,Data.setting,r,time]

def Test (v : PhysicalTest.Point) (σ : Trace.Settings) (j : Flag) (a : Label) (s : Piece)
    (m : Half) :=
  Pass v (pulseAt σ j s) a m s (Spatial.sq (gear v j))

def Turn (x : Sample) (σ : Trace.Settings) (j : Flag) (a : Label) (s : Piece) (m : Half) :=
  ∀ p : Pose x, Set x σ p → ∀ y : (body x).Point, mark x y = a →
    ∀ t, s.contains t → 0 < m.val (loc (time.rest p) (x.specimen.index j) y t)

theorem valid (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (e : j ≠ .guard) (g : Test v σ j a s m) :
    ∀ᶠ i in ℱ, Turn (X i) σ j a s m := by
  filter_upwards [pass_all h box (gear_limit h box e) g] with i ok p hp y hy t ht
  let d := (X i).specimen
  let k := d.index j
  let φ (r : Time) := denom (d.body.hinge k).w r.val *
    m.val (loc (time.rest p) k y r)
  have b : Quad φ := by
    by_cases a : k ∈ d.body.tree.path y.face
    · exact projected _ a _
    refine ⟨m.val (d.body.motion.place (time.rest p) y),0,
      Spatial.sq (d.body.hinge k).w*m.val (d.body.motion.place (time.rest p) y),
      fun r => ?_⟩
    rw [show φ r = denom (d.body.hinge k).w r.val *
      m.val (loc (time.rest p) k y r) from rfl]
    erw [stationary _ _ a]
    unfold denom
    ring_nf
    rfl
  apply pos_of_mul_pos_right _ (denom_pos (d.body.hinge k).w t.val).le
  apply b.positive s _ t ht
  let w : View (X i) a (pulseAt σ j s) :=
    ⟨face y.face,hy,fun r => put (time.rest p) k (s.atTime r),
      fun r => clocked hp j (s.atTime r)⟩
  have u : number w.panel = y.face := number_face _
  have q (r : Fin 3) : w.place y.p r = loc (time.rest p) k y (s.atTime r) := by
    rw [View.place,u]
    rfl
  have a' := ok w y.p (by rw [u];exact y.mem)
  intro r
  have z := a' r
  rw [show w.place y.p = _ from funext q] at z
  exact z

end Finish
end
end Bloom.Plan.MeshCert
