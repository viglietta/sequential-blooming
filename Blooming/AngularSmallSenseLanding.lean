import Blooming.AngularSmallSenseMeasured
import Blooming.AngularSmallSenseZeroWindow
import Blooming.AngularSmallSenseWork
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

open Cert.Ref.Axes (Slot)
open Cert.Ref.Tangent (normal)
open Trend (stage)
namespace View
variable (j : View ℱ X s) (h : Trend ℱ c X truth)
include j h

theorem cast_axes {a b b' : V} {G : α → V} {k : ℕ}
    (p : Close ℱ (shift X) (fun i => moveAxis (X i) (s i) (G i)) (fun _ => b) b)
    (q : Close ℱ (shift X) G (fun _ => b') b')
    (l : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => a) a)
    (z : dot (pt truth Tangent.normal) a = 0) :
    Near ℱ (shift X) (fun i => dot (G i) (castA (X i) (s i) k))
      (fun _ => dot b a) (dot b a) := by
  have e := (j.read h p l).sub ((j.signed h l).mul (q.dot h.wallNormal))
  exact e.change (fun i => (projected _ _ _ _).symm) (fun i => by rw [z,zero_mul,sub_zero])
    (by rw [z,zero_mul,sub_zero])

theorem hit {a : V} {k : ℕ} {m n : Slot} (t : Sight a m n) (u : Inside m n)
    (l : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => a) a)
    (z : dot (pt truth Tangent.normal) a = 0) :
    ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)),
      Footprint f (X i).input (X i).axes (castA (X i) (s i) k)
        (approx (c i) (X i) m) (approx (c i) (X i) n) ∧
      LowerSite (X i) (s i) ((X i).ptAt k) (gainA (X i) (s i)) := by
  have p := j.transport h h.axis_nearR.left j.radial
  have q := j.transport h h.axis_nearD.left j.depth
  have r := (j.cast_axes h p h.axis_nearR l z)
  have d := (j.cast_axes h q h.axis_nearD l z)
  have ar := (j.read h p l).left
  have ad := (j.read h q l).left
  rw [t.1] at r ar
  rw [t.2] at d ad
  have b : |target m| < 5000 := by rw [abs_lt];constructor <;> linarith only [u.1]
  have c₁ : |target n| < 5000 := by rw [abs_lt];constructor <;> linarith only [u.2]
  filter_upwards [h.track (P:=fun i => castA (X i) (s i) k) r d (fun _ => rfl)
    (fun _ => rfl) b c₁,ar.eventually (Icc_mem_nhds u.1.1 u.1.2),
    ad.eventually (Icc_mem_nhds u.2.1 u.2.2),j.far h,j.positive h] with i fp wr wd far pos f
  exact ⟨fp f,⟨⟨wr,wd⟩,far,pos⟩⟩

end View
end
end Bloom.Plan.MeshCert.Accuracy
