import Blooming.CornerFinishDispatch
import Blooming.CornerApproachTargets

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
abbrev ClockAt (x : Sample) := Setting (N x+16)

def Fixed (x : Sample) (σ : Trace.Settings) (p : ClockAt x) :=
  ∀ j, p (x.specimen.index j) = if σ j then time.finish else time.start

theorem clocked {p : ClockAt x} (q : Fixed x σ p) (j : Flag) (t : Time) :
    Shows x.specimen (pulse σ j t.val) (put p (x.specimen.index j) t) := by
  intro k
  by_cases e : k = j
  · simp [put,e,pulse]
  have a : x.specimen.index k ≠ x.specimen.index j := by simp [Data.index,e]
  cases r : σ k <;> simp [put,a,pulse,e,q k,r,time]

def Turn (x : Sample) (σ : Trace.Settings) (j : Flag) (a : Label) (s : Piece) (m : Half) :=
  ∀ p : Setting (N x+16), Fixed x σ p → ∀ y : (body x).Point, mark x y = a →
    ∀ t, s.contains t → 0 < m.val (loc p (x.specimen.index j) y t)

theorem valid (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (e : j ≠ .guard) (g : Test v σ j a s m) :
    ∀ᶠ i in ℱ, Turn (X i) σ j a s m := by
  filter_upwards [pass_all h box (gear_limit h box e) g] with i ok p hp y hy t ht
  let d := (X i).specimen
  let k := d.index j
  let φ (r : Time) := denom (d.body.hinge k).w r.val *
    m.val (loc p k y r)
  have b : Quad φ := by
    by_cases a : k ∈ d.body.tree.path y.face
    · exact projected _ a _
    refine ⟨m.val (d.body.motion.place p y),0,
      Spatial.sq (d.body.hinge k).w*m.val (d.body.motion.place p y),
      fun r => ?_⟩
    rw [show φ r = denom (d.body.hinge k).w r.val *
      m.val (loc p k y r) from rfl]
    erw [stationary _ _ a]
    unfold denom
    ring_nf
  apply pos_of_mul_pos_right _ (denom_pos (d.body.hinge k).w t.val).le
  apply b.positive s _ t ht
  let w : View (X i) a (pulseAt σ j s) :=
    ⟨face y.face,hy,fun r => put p k (s.atTime r),
      fun r => clocked hp j (s.atTime r)⟩
  have u : number w.panel = y.face := number_face _
  have q (r : Fin 3) : w.place y.p r = loc p k y (s.atTime r) := by
    rw [View.place,u]
    rfl
  have a' := ok w y.p (by rw [u];exact y.mem)
  intro r
  have z := a' r
  rw [show w.place y.p = _ from funext q] at z
  exact z

def real (u : Band) (x : Sample) (σ : Trace.Settings) (j : Flag) :=
  (∀ b ∈ u.major, Turn x σ j b u.strip u.cut.real) ∧
  (∀ b ∈ u.minor, Turn x σ j b u.strip u.cut.real.neg)

theorem transfer (u : Band) (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (e : j ≠ .guard) (g : u.passed σ j = true) :
    ∀ᶠ i in ℱ, real u (X i) σ j := by
  rw [Band.passed,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at g
  apply Eventually.and
  · exact Realize.members u.major _ (fun _ m => valid h box e (Code.pass box (g.1 _ m)))
  apply Realize.members
  intro b t
  rw [← Code.Cut.neg]
  exact valid h box e (Code.pass box (g.2 b t))

def Separate (x : Sample) (p : ClockAt x) (j : Flag) (k : Key) :=
  ∀ y z : (body x).Point, mark x y = k.1 → mark x z = k.2 →
    Moves p (x.specimen.index j) y →
    x.specimen.index j ∉ (body x).tree.path z.face →
    ∀ t : Time, 0 < t.val →
      loc p (x.specimen.index j) y t ≠ (body x).motion.place p z

theorem solved {l : List Band} {k : Key} (h : ∀ u ∈ l, real u x σ j)
    (e : settled l k = true) : ∀ p, Fixed x σ p → Separate x p j k := by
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

end Transit
end Finish
end
end Bloom.Plan.MeshCert
