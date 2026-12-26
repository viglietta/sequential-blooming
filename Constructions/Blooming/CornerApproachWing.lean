import Blooming.CornerApproachParts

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
variable {w : Bool}

def partialCheck (w : Bool) (c : Code.Cut) (σ : Trace.Settings) (j : Flag) (s : Piece) :=
  (samples w).all fun k => (List.finRange 3).all fun i =>
    Cert.Expr.positive bounds (Code.triangle c σ j s (some .Q) k i)

theorem partialPass (box : Cert.Brackets bounds v) {c : Code.Cut}
    (ok : partialCheck w c σ j s = true) {k : Token} (e : InSlice w k) (r : Fin 3) :
    0 < evaluate c.real s r (Spatial.sq (gear v j))
      (fun t => trace v (pulseAt σ j s t) (some .Q) (target v k)) := by
  obtain ⟨k,e,z⟩ := simple v e
  rw [←z,←Code.eval_triangle]
  exact Cert.Expr.pos Cert.realRoot box
    (List.all_eq_true.mp (List.all_eq_true.mp ok _ e) r (by simp))

theorem partialAt (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (e : j ≠ .guard) {c : Code.Cut} (ok : partialCheck w c σ j s = true) :
    ∀ᶠ i in ℱ, ∀ r : Fin 3, ∀ b : View (X i) (some .Q) (pulseAt σ j s),
      ∀ k, InSlice w k →
      0 < evaluate c.real s r (Spatial.sq (((F X i).body.hinge ((F X i).index j)).w))
        (b.place (sample (X i) k)) := by
  apply eventually_all.mpr
  intro r
  apply changeIndex
  let π := @Sigma.fst α (fun i => View (X i) (some .Q) (pulseAt σ j s))
  have u : Tendsto π (comap π ℱ) ℱ := tendsto_comap
  apply eventually_all.mpr
  intro k
  by_cases m : InSlice w k
  · have a := (gear_limit h box e).comp u
    have b := uniform (p:=pulseAt σ j s) (k:=k) (a:=some .Q) h box (by decide)
    have t := ((smooth c.real s r).tendsto _).comp (a.prodMk_nhds b)
    exact (t.eventually (lt_mem_nhds (partialPass box ok m r))).mono fun _ z _ => z
  exact Eventually.of_forall fun _ g => (m g).elim

def PartialTurn (x : Sample) (σ : Trace.Settings) (j : Flag) (w : Bool) (s : Piece) (m : Half) :=
    ∀ p, Fixed x σ p → ∀ y : (body x).Point, Part w (face (n:=N x) y.face) →
      ∀ t, s.contains t → 0 < m.val (loc p (x.specimen.index j) y t)

theorem partialTurn (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (e : j ≠ .guard) (m : j ∈ steps (some .Q))
    {c : Code.Cut} (ok : partialCheck w c σ j s = true) :
    ∀ᶠ i in ℱ, PartialTurn (X i) σ j w s c.real := by
  filter_upwards [partialAt h box e ok] with i a p hp y hy t ht
  let d := (X i).specimen
  let k := d.index j
  let φ (r : Time) := denom (d.body.hinge k).w r.val * c.real.val (loc p k y r)
  have yq : mark (X i) y = some .Q := hy.1
  have b : Quad φ := projected p ((reflected (X i) y e).mpr (by rw [yq]; exact m)) _
  apply pos_of_mul_pos_right _ (denom_pos (d.body.hinge k).w t.val).le
  apply b.positive s _ t ht
  let u : View (X i) (some .Q) (pulseAt σ j s) :=
    ⟨face y.face,hy.1,fun r => put p k (s.atTime r),fun r => clocked hp j (s.atTime r)⟩
  have p₀ : number u.panel = y.face := number_face _
  have q (r : Fin 3) : u.place y.p r = loc p k y (s.atTime r) := by
    rw [View.place,p₀]
    rfl
  intro r
  have z := from_slice (f:=u.panel) (x:=X i) (w:=w) hy (p:=y.p) (by rw [p₀];exact y.mem)
    (linear c.real u s r (Spatial.sq (d.body.hinge k).w)) (a r u)
  rw [show u.place y.p = _ from funext q] at z
  exact z

def PartialPair (x : Sample) (σ : Trace.Settings) (j : Flag) (w : Bool) (a : Label) :=
  ∀ p, Fixed x σ p → ∀ y z : (body x).Point,
    Part w (face (n:=N x) y.face) → mark x z = a →
    x.specimen.index j ∉ (body x).tree.path z.face → ∀ t : Time,
    loc p (x.specimen.index j) y t ≠ (body x).motion.place p z

theorem partialPair (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (e : j ≠ .guard) (m : j ∈ steps (some .Q))
    {c : Code.Cut} (u : partialCheck w c σ j .whole = true)
    (b : Code.check c.opposite σ j .whole a = true) :
    ∀ᶠ i in ℱ, PartialPair (X i) σ j w a := by
  filter_upwards [partialTurn h box e m u, valid h box e (Code.pass box b)]
    with i r l p hp y z hy hz still t hit
  have f := r p hp y hy t t.property
  have g := l p hp z hz t t.property
  rw [stationary _ _ still,Code.Cut.neg,Half.opp] at g
  rw [hit] at f
  exact (neg_pos.mp g).not_ge f.le

end Transit
end Finish
end
end Bloom.Plan.MeshCert
