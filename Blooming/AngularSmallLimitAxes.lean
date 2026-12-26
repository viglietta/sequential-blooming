import Blooming.AngularSmallLimitFrame

namespace Bloom.Angular.Fan.Round
open Plan Plan.EmitPlane Target Spatial Realize Filter Topology
open Cert.Ref
open Cert.Ref.Panel (U pt)
noncomputable section
variable {n : Nat} {b : Seed n} {α : Type} {ℱ : Filter α}
    {v : Tangent.Point} {k : α → Nat} {y : ∀ i, Seed (k i)} {p : α → Nat}

theorem depth_scale (g : Strong b) : ∃ t : ℝ, 0 < t ∧
    real b.D = t • cross (real b.S) (real b.R) := by
  have sp : 0 < (b.sScale:ℝ) := by linarith only [g.1.s]
  have dp : 0 < (b.dScale:ℝ) := by linarith only [g.1.d]
  have rp : 0 < (b.rScale:ℝ) := by linarith only [g.1.r]
  refine ⟨(b.dScale:ℝ) / ((b.sScale:ℝ) * b.rScale),by positivity,?_⟩
  have e (x y : PointQ) : real (Planes.wedge x y) = cross (real x) (real y) := by
    ext <;> simp [real,Planes.wedge,cross]
  rw [Seed.S,Seed.R,Seed.D,transport_smul,transport_smul,transport_smul,
    e,left_scale,cross_smul,smul_smul,smul_smul]
  congr 1
  field_simp

structure Approach (ℱ : Filter α) (y : ∀ i, Seed (k i)) (v : Tangent.Point) : Prop where
  radial : Tendsto (fun i => real (y i).R) ℱ (𝓝 (arm v))
  depth : Tendsto (fun i => real (y i).D) ℱ (𝓝 (cross (U v .c) (arm v)))
  height : Tendsto (fun i => real (y i).S) ℱ (𝓝 (U v .c))
  parent : Tendsto (fun i => front (y i)) ℱ (𝓝 (U v .C))

theorem Approach.align (g : Approach ℱ y v) (w : ∀ i, Window (y i)) :
    MeshCert.Align ℱ (fun i => (w i).axes) v := ⟨g.radial,g.depth,g.height⟩

theorem approach (box : Cert.Brackets Cert.Ref.bounds v)
    (x : Tendsto (fun i => ((y i).u:ℝ)) ℱ (𝓝 (v .u)))
    (prec : Tendsto (fun i => Scale.dyadic (p i)) ℱ (𝓝 0))
    (zone : ∀ᶠ i in ℱ, Near (y i).u) (bits : ∀ᶠ i in ℱ, 60 ≤ p i) :
    Approach ℱ (fun i => normalize (y i) (p i)) v := by
  let a i := normalize (y i) (p i)
  have z : ∀ᶠ i in ℱ, Strong (a i) := (zone.and bits).mono (fun _ h => strong h.2 h.1)
  have m := zone.mono (fun i h => all (y i) (p i) h)
  have positive := unit v box
  have R : Tendsto (fun i => real (a i).R) ℱ (𝓝 (arm v)) := by
    rw [(start v).1]
    apply directional (length_limit prec (m.mono fun _ h => h.1))
      tendsto_const_nhds positive.1
    filter_upwards [z] with i g
    exact ⟨(a i).rScale,by linarith only [g.1.r],transport_smul _ _⟩
  have S : Tendsto (fun i => real (a i).S) ℱ (𝓝 (U v .c)) := by
    rw [(start v).2.1]
    have f : Continuous baseVec := by unfold baseVec cross;fun_prop
    apply directional (length_limit prec (m.mono fun _ h => h.2.2.1))
      ((f.tendsto _).comp x) positive.2.1
    filter_upwards [z] with i g
    refine ⟨(a i).sScale,by linarith only [g.1.s],?_⟩
    rw [Seed.S,transport_smul,base_eq]
    rfl
  have D : Spatial.sq (cross (U v .c) (arm v)) = 1 := by
    rw [swing_cross,child_one box,arm,Panel.unitE,Panel.perpendicular]
    norm_num
  refine ⟨R,?_,S,?_⟩
  · have g := directional (length_limit prec (m.mono fun _ h => h.2.1))
      (tend_cross S R) (by rw [D];norm_num) (z.mono fun _ h => depth_scale h)
    rw [unit_dir D] at g
    exact g
  rw [(start v).2.2]
  apply directional (length_limit prec (m.mono fun _ h => h.2.2.2))
    tendsto_const_nhds positive.2.2
  filter_upwards [z] with i g
  exact ⟨(a i).cScale,by linarith only [g.2],transport_smul _ _⟩

end
end Bloom.Angular.Fan.Round
