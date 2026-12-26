import Blooming.CornerExitHigh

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

namespace Transit.GateV
open Contact (edgeScore stopFoot)
open Cert.Ref
variable {p : ClockAt x}

def Primed (v : PhysicalTest.Point) (x : Sample) (p : ClockAt x) :=
  0 < PanelB.q v (stopFoot x p 4) ∧ PanelB.g v (stopFoot x p 4) < 0 ∧
  Contact.signedA x p 22 < 0 ∧ Contact.signedA x p 23 < 0

def band (x : Sample) (p : ClockAt x) (s : Fixed x state p) :
    View x (some .Q) snaps :=
  ⟨Pattern.W,rfl,fun r => put p (x.specimen.index .V) (Piece.whole.atTime r),
    fun r => clocked s .V (Piece.whole.atTime r)⟩

theorem high_entry (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ r : Fin 3, ∀ b : View (X i) (some .Q) snaps,
      ∀ k, InSlice true k → ¬(k = .inl 4 ∧ r = 0) →
      0 < evaluate (shadow v) .whole r
        (Spatial.sq (((F X i).body.hinge ((F X i).index .V)).w))
        (b.place (sample (X i) k)) := by
  apply eventually_all.mpr
  intro r
  apply changeIndex
  let π := @Sigma.fst α (fun i => View (X i) (some .Q) snaps)
  have u : Tendsto π (comap π ℱ) ℱ := tendsto_comap
  apply eventually_all.mpr
  intro k
  by_cases m : InSlice true k ∧ ¬(k = .inl 4 ∧ r = 0)
  · have a := (gear_limit h box (j:=.V) (by decide)).comp u
    have b := uniform (p:=snaps) (k:=k) (a:=some .Q) h box (by decide)
    have t := ((smooth (shadow v) .whole r).tendsto _).comp (a.prodMk_nhds b)
    exact (t.eventually (lt_mem_nhds (projected_high box m.1 r m.2))).mono fun _ z _ _ => z
  exact Eventually.of_forall fun _ f g => (m ⟨f,g⟩).elim

theorem start_v (s : Fixed x state p) :
    put p (x.specimen.index .V) time.start = p := by
  funext i
  by_cases e : i = x.specimen.index .V
  · subst i
    have a : p (x.specimen.index .V) = time.start := s .V
    simp [put,a]
  simp [put,e]

theorem initial_high (s : Fixed x state p) (b : Primed v x p) (k : ℝ) :
    0 < evaluate (shadow v) .whole 0 k ((band x p s).place (sample x (.inl 4))) := by
  change 0 < (1+time.start.val^2*k)*(shadow v).val
    ((body x).world (put p (x.specimen.index .V) time.start) (number Pattern.W) (x.specimen.node 4))
  rw [start_v s,show time.start.val = 0 from rfl,shadow_eq]
  change 0 < (1+(0:ℝ)^2*k)*(-edgeScore v (-4) (stopFoot x p 4))
  unfold edgeScore
  linarith only [b.1,b.2.1]

theorem high_pass (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ p, Fixed (X i) state p → Primed v (X i) p →
      ∀ y : (body (X i)).Point, y.face = number Pattern.W → ∀ t : Time,
      0 < (shadow v).val (loc p ((X i).specimen.index .V) y t) := by
  filter_upwards [high_entry h box] with i a p hp b y hy t
  let x := X i
  let d := x.specimen
  let k := d.index .V
  let φ (r : Time) := denom (d.body.hinge k).w r.val * (shadow v).val (loc p k y r)
  have mq : mark x y = some .Q := by unfold mark; rw [hy,face_number]; rfl
  have q : Quad φ := projected p ((reflected x y (j:=.V) (by decide)).mpr (by rw [mq]; decide)) _
  apply pos_of_mul_pos_right _ (denom_pos (d.body.hinge k).w t.val).le
  apply q.positive .whole _ t t.property
  let u := band x p hp
  have p₀ : number u.panel = y.face := hy.symm
  have g (r : Fin 3) : u.place y.p r = loc p k y (Piece.whole.atTime r) := by
    rw [View.place,p₀]
    rfl
  intro r
  let w := Spatial.sq (d.body.hinge k).w
  have base : Part true u.panel := ⟨rfl,iff_of_true rfl rfl⟩
  have z := from_slice (f:=u.panel) (x:=x) base (p:=y.p) (by rw [p₀];exact y.mem)
    (linear (shadow v) u .whole r w) (fun j e => by
      by_cases c : j = .inl 4 ∧ r = 0
      · rcases c with ⟨rfl,rfl⟩
        exact initial_high hp b _
      exact a r u j e c)
  rw [show u.place y.p = _ from funext g] at z
  exact z

end Transit.GateV
end Finish
end
end Bloom.Plan.MeshCert
