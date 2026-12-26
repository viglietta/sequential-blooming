import Blooming.CornerFinishRows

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

variable {I : Type} {a : Label}

theorem changeIndex {B : α → Type} {p : ∀ i, B i → Prop}
    (h : ∀ᶠ t : Σ i, B i in comap Sigma.fst ℱ, p t.1 t.2) :
    ∀ᶠ i in ℱ, ∀ b, p i b :=
  (eventually_comap.mp h).mono fun i e b => e ⟨i,b⟩ rfl

structure View (x : Sample) (a : Label) (z : I → Flag → ℝ) where
  panel : Pattern.Face (N x)
  side : kind panel = a
  clock : I → Fin (N x+16) → Time
  agrees : ∀ t, Shows x.specimen (z t) (clock t)

variable {p : I → Flag → ℝ}
def View.place (e : View x a p) (y : V) (k : I) :=
  (body x).world (e.clock k) (number e.panel) y

theorem permitted (i : View x a p) : Flag.guard ∉ steps a := by
  rw [← i.side]
  generalize i.panel = j
  rcases j with _|⟨g|k⟩
  · simp [kind,steps]
  · cases g <;> simp [kind,steps,fixedRoute]
  · simp [kind,steps,fixedRoute]

theorem uniform (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) {k : Token}
    (q : Flag.guard ∉ steps a) :
    Tendsto (fun e : Σ i, View (X i) a p => e.2.place (sample (X e.1) k))
      (comap Sigma.fst ℱ) (𝓝 (fun t => trace v (p t) a (target v k))) := by
  have m := sample_limit h box k
  have b : Tendsto (fun i => mag (sample (X i) k)) ℱ (𝓝 (mag (target v k))) :=
    (tend_dot m m).sqrt
  have d := (full h box).tail.mul (b.const_add 1)
  rw [zero_mul] at d
  let π := @Sigma.fst α (fun i => View (X i) a p)
  have u : Tendsto π (comap π ℱ) ℱ := tendsto_comap
  apply tendsto_pi_nhds.mpr
  intro t
  have r := (travel h box (p t) q m).comp u
  apply r.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (d.comp u)
  intro e
  have y := distortion (F X e.1) (e.2.agrees t) e.2.panel (sample (X e.1) k)
  erw [e.2.side,dist_comm] at y
  exact y

variable {B : Type} [TopologicalSpace B] {b : B} {S : α → B}

theorem project (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (q : Flag.guard ∉ steps a) (l : Tendsto S ℱ (𝓝 b))
    {score : B → (I → V) → ℝ} (c : Continuous (fun z : B × (I → V) => score z.1 z.2))
    (d : ∀ k, a ∈ rows k → 0 < score b (fun t => trace v (p t) a (target v k))) :
    ∀ᶠ i in ℱ, ∀ e : View (X i) a p,
      ∀ k, a ∈ rows k → 0 < score (S i) (e.place (sample (X i) k)) := by
  apply changeIndex
  let π := @Sigma.fst α (fun i => View (X i) a p)
  have u : Tendsto π (comap π ℱ) ℱ := tendsto_comap
  apply eventually_all.mpr
  intro k
  by_cases m : a ∈ rows k
  · have w := (l.comp u).prodMk_nhds (uniform (p:=p) (k:=k) h box q)
    have r := (c.tendsto _).comp w
    exact (r.eventually (lt_mem_nhds (d k m))).mono fun _ e _ => e
  exact Eventually.of_forall fun _ g => (m g).elim

end Finish
end
end Bloom.Plan.MeshCert
