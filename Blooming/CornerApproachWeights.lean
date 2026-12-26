import Blooming.CornerApproachScore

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

namespace Transit.GateC

theorem high_entry (d : Bool) (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ r : Fin 3, ∀ b : View (X i) (some .Q) snaps,
      ∀ k, InSlice true k → r ≠ 2 →
      0 < evaluate (shadow v (level d)) .whole r
        (Spatial.sq (((F X i).body.hinge ((F X i).index .C)).w))
        (b.place (sample (X i) k)) := by
  apply eventually_all.mpr
  intro r
  apply changeIndex
  let π := @Sigma.fst α (fun i => View (X i) (some .Q) snaps)
  have u : Tendsto π (comap π ℱ) ℱ := tendsto_comap
  apply eventually_all.mpr
  intro k
  by_cases m : InSlice true k ∧ r ≠ 2
  · have a := (gear_limit h box (j:=.C) (by decide)).comp u
    have b := uniform (p:=snaps) (k:=k) (a:=some .Q) h box (by decide)
    have t := ((smooth (shadow v (level d)) .whole r).tendsto _).comp (a.prodMk_nhds b)
    exact (t.eventually (lt_mem_nhds (projected_high box d m.1 r m.2))).mono fun _ z _ _ => z
  exact Eventually.of_forall fun _ f g => (m ⟨f,g⟩).elim

theorem mix (v : PhysicalTest.Point) {c : ℝ} (a : 47/10 ≤ c) (b : c ≤ 48/10)
    (i : Fin 3) (k : ℝ) (w : Fin 3 → V)
    (z : ∀ d, 0 < evaluate (shadow v (level d)) .whole i k w) :
    0 < evaluate (shadow v c) .whole i k w := by
  let f (r : ℝ) := evaluate (shadow v r) .whole i k w
  have e : f c = (48-10*c)*f (47/10) + (10*c-47)*f (48/10) := by
    simp only [f,evaluate,coefficient,shadow_eq,Contact.edgeScore]
    split <;> ring
  have l : 0 < f (47/10) := z false
  have r : 0 < f (48/10) := z true
  change 0 < f c
  rw [e]
  rcases a.eq_or_lt with u|u
  · rw [←u]
    linarith only [l]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [b]) l.le)
    (mul_pos (by linarith only [u]) r)

def band (x : Sample) (p : ClockAt x) (s : Fixed x Route.work p) :
    View x (some .Q) snaps :=
  ⟨Pattern.W,rfl,fun r => put p (x.specimen.index .C) (Piece.whole.atTime r),
    fun r => by
      have e : snaps r = pulse Route.work .C (Piece.whole.atTime r).val := by
        funext j;cases j <;> rfl
      rw [e]
      exact clocked s .C _⟩

theorem end_c {p : ClockAt x} (s : Fixed x Route.work p) :
    put p (x.specimen.index .C) time.finish = p := by
  funext i
  by_cases e : i = x.specimen.index .C
  · subst i
    have a : p (x.specimen.index .C) = time.finish := s .C
    simp [put,a]
  simp [put,e]

theorem support (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ p, Fixed (X i) Route.work p → ∀ c, 47/10 ≤ c → c ≤ 48/10 →
      ∀ y : (body (X i)).Point, y.face = number Pattern.W →
      Contact.edgeScore v c ((body (X i)).motion.place p y) < 0 →
      ∀ t : Time, Contact.edgeScore v c (loc p ((X i).specimen.index .C) y t) < 0 := by
  filter_upwards [eventually_all.mpr (fun b => high_entry b h box)] with i a p hp c lo hi y hy z t
  let x := X i
  let d := x.specimen
  let k := d.index .C
  let φ (r : Time) := denom (d.body.hinge k).w r.val * (shadow v c).val (loc p k y r)
  have mq : mark x y = some .Q := by unfold mark; rw [hy,face_number]; rfl
  have q : Quad φ := projected p ((reflected x y (j:=.C) (by decide)).mpr (by rw [mq]; decide)) _
  rw [←neg_pos,←shadow_eq]
  apply pos_of_mul_pos_right _ (denom_pos (d.body.hinge k).w t.val).le
  apply q.positive .whole _ t t.property
  let u := band x p hp
  have p₀ : number u.panel = y.face := hy.symm
  have g (r : Fin 3) : u.place y.p r = loc p k y (Piece.whole.atTime r) := by
    rw [View.place,p₀]
    rfl
  intro r
  by_cases f : r = 2
  · subst r
    change 0 < denom _ _ * (shadow v c).val
      ((body x).motion.place (put p (x.specimen.index .C) time.finish) y)
    rw [end_c hp,shadow_eq]
    exact mul_pos (denom_pos _ _) (neg_pos.mpr z)
  let w := Spatial.sq (d.body.hinge k).w
  have base : Part true u.panel := ⟨rfl,iff_of_true rfl rfl⟩
  have m := mix v lo hi r w (u.place y.p) (fun b =>
    from_slice (f:=u.panel) (x:=x) base (p:=y.p) (by rw [p₀];exact y.mem)
      (linear (shadow v (level b)) u .whole r w) (fun j e => a b r u j e f))
  rw [show u.place y.p = _ from funext g] at m
  exact m

end Transit.GateC
end Finish
end
end Bloom.Plan.MeshCert
