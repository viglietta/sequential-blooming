import Blooming.CornerFinishBand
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

def anchored (m : Half) (o : V) : Half := ⟨m.w, dot m.w o⟩

def except (v : PhysicalTest.Point) (σ : Trace.Settings) (j : Flag) (a : Label)
    (m : Half) (k : Token) :=
  ∀ t, a ∈ rows t → t ≠ k → ∀ i : Fin 3,
    0 < evaluate (anchored m (target v k)) .whole i (Spatial.sq (gear v j))
      (fun r => trace v (pulseAt σ j .whole r) a (target v t))

def PointScore (x : Sample) (p : Pose x) (j : Flag) (f : Fin (N x+17))
    (m : Half) (t : Time) (y : V) :=
  m.val ((body x).world (put (time.rest p) (x.specimen.index j) t) f y)

theorem PointScore.linear (x : Sample) (p : Pose x) (j : Flag) (f : Fin (N x+17))
    (m : Half) (t : Time) :
    Linear (PointScore x p j f m t) := by
  obtain ⟨u,c,q⟩ := affine_path (body x) (put (time.rest p) (x.specimen.index j) t)
    ((body x).tree.path f) m.w
  refine ⟨u,c-m.c,fun y => ?_⟩
  rw [PointScore,Half.val,Solid.world,q]
  ring

theorem arc_quad {d : Solid n} (u : Setting n) (i : Fin n) (f : Fin (n+1))
    (m : Half) (y : V) :
    Quad (fun t => denom (d.hinge i).w t.val *
      m.val (d.action.place (put u i t) (d.tree.path f) y)) := by
  let l := d.tree.path f
  by_cases a : i ∈ d.tree.path f
  · obtain ⟨v,next,r⟩ := d.tree.split a
    let z := d.action.place u v y
    let b := d.tree.path (d.tree.parent i)
    have e₀ (t : Time) : m.val (d.action.place (put u i t) (d.tree.path f) y) =
        m.val (d.action.place u b ((d.hinge i).act t.val z)) := by
      rw [r,Action.append,outside _ _ (d.tree.prior _)]
      change m.val (d.action.place u b (d.action.act i (put u i t i)
        (d.action.place _ v y))) = _
      rw [outside u i next,show put u i t i = t by simp [put]]
      rfl
    obtain ⟨w,k,e⟩ := affine_path d u b m.w
    let o := (d.hinge i).origin
    obtain ⟨m₀,m₁,m₂,r⟩ := scaled (d.hinge i).w w (z-o) (dot w o+k-m.c)
    refine ⟨m₀,m₁,m₂,fun t => ?_⟩
    dsimp only at r ⊢
    rw [←r,e₀,Half.val,e]
    change _ * (dot w (o+turn _ _ (z-o)) + k - m.c) = _
    rw [dot_plus]
    ring
  let z := m.val (d.action.place u l y)
  refine ⟨z,0,Spatial.sq (d.hinge i).w*z,fun t => ?_⟩
  change denom (d.hinge i).w t.val *
    m.val (d.action.place (put u i t) (d.tree.path f) y) = _
  rw [outside _ _ a]
  unfold denom z l
  ring

set_option maxHeartbeats 1400000 in
theorem except_rows (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {k : Token} (e : j ≠ .guard) (ok : except v σ j a m k) :
    ∀ᶠ i in ℱ, ∀ p : Pose (X i), Set (X i) σ p →
      ∀ y : (body (X i)).Point, mark (X i) y = a →
      ∀ t, a ∈ rows t → t ≠ k → ∀ r : Time,
        0 < PointScore (X i) p j y.face (anchored m (sample (X i) k)) r (sample (X i) t) := by
  let sig := pulseAt σ j .whole
  have g := (gear_limit h box e).prodMk_nhds (sample_limit h box k)
  have l (t : Token) (r : Fin 3) : ∀ᶠ i in ℱ, ∀ E : View (X i) a sig,
      a ∈ rows t → t ≠ k →
      0 < evaluate (anchored m (sample (X i) k)) .whole r
        (Spatial.sq (((F X i).body.hinge ((F X i).index j)).w)) (E.place (sample (X i) t)) := by
    by_cases z : a ∈ rows t ∧ t ≠ k
    swap
    · exact Eventually.of_forall fun _ _ u q => (z ⟨u,q⟩).elim
    by_cases q : Flag.guard ∈ steps a
    · exact Eventually.of_forall fun _ E => ((permitted E) q).elim
    let π := @Sigma.fst α (fun i => View (X i) a sig)
    let fn (q : (ℝ × V) × (Fin 3 → V)) := evaluate (anchored m q.1.2) .whole r q.1.1 q.2
    have c : Continuous fn := by
      unfold fn evaluate coefficient anchored Half.val dot
      by_cases w : r = 1 <;> simp only [w,ite_true,ite_false] <;> fun_prop
    have u : Tendsto π (comap π ℱ) ℱ := tendsto_comap
    have w := (g.comp u).prodMk_nhds (uniform (p:=sig) (k:=t) h box q)
    have n := (c.tendsto _).comp w
    apply changeIndex
    exact (n.eventually (lt_mem_nhds (ok t z.1 z.2 r))).mono fun _ b _ _ => b
  filter_upwards [eventually_all.mpr (fun t => eventually_all.mpr (l t))]
    with i u p hp y hy t ht ty r
  let d := (X i).specimen
  let E : View (X i) a sig := ⟨face y.face,hy,
    fun r => put (time.rest p) (d.index j) (Piece.whole.atTime r),
    fun r => clocked hp j _⟩
  have e : number E.panel = y.face := number_face _
  let w := anchored m (sample (X i) k)
  have b := arc_quad (d:=body (X i)) (time.rest p) (d.index j) y.face w (sample (X i) t)
  apply pos_of_mul_pos_right _ (denom_pos (d.body.hinge (d.index j)).w r.val).le
  apply b.positive .whole _ r r.property
  intro index
  have q := u t index E ht ty
  have eq (b : Fin 3) : E.place (sample (X i) t) b =
      (body (X i)).world (E.clock b) y.face (sample (X i) t) := by rw [View.place,e]
  rw [show E.place (sample (X i) t) = _ from funext eq] at q
  exact q

end Finish
end
end Bloom.Plan.MeshCert
