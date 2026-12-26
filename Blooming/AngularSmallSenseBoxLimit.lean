import Blooming.AngularSmallSenseBox
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Filter Topology
open Plan.MeshCert.Past (Limits)
open Realize (tend_dot atCorner)

theorem stable {α : Type} {ℱ : Filter α} {x : PhysicalTest.Point} {F : α → Sample}
    (box : Cert.Brackets Cert.Ref.bounds x) (s : Limits ℱ F x) :
    ∀ᶠ i in ℱ, Box (F i) := by
  have l := (s.legacy box).corners
  have p : Tendsto (fun i => pos (F i) 6) ℱ (𝓝 (atCorner x 6)) := l 6 (by decide)
  have q : Tendsto (fun i => pos (F i) 4) ℱ (𝓝 (atCorner x 4)) := l 4 (by decide)
  have t : Tendsto (fun i => pos (F i) 28) ℱ (𝓝 (atCorner x 28)) :=
    Sample.endpoint28 box s.align l s.time
  obtain ⟨a,b,c,d₁,e,f⟩ := check
  filter_upwards [
    eventually box a (radial_value 6) (tend_dot s.align.radial p),
    eventually box b (depth_value 6) (tend_dot s.align.depth p),
    eventually box c (radial_value 4) (tend_dot s.align.radial q),
    eventually box d₁ (depth_value 4) (tend_dot s.align.depth q),
    eventually box e (radial_value 28) (tend_dot s.align.radial t),
    eventually box f (depth_value 28) (tend_dot s.align.depth t)] with i j k m n y z
  norm_num only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] at j k m n y z
  exact ⟨j,abs_le.mpr k,m,n,y,z⟩

theorem uniform : Forge.Uniform Box :=
  Forge.lift_samples Box (fun _ _ box s => stable box s)

end Local
end
end Bloom.Angular.Sense
