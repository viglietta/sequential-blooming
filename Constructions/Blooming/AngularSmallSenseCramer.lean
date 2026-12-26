import Blooming.AngularSmallSenseStill
import Blooming.AngularSmallSenseDrifting
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

variable {b : α → ℝ} {A B C D E F : α → V} {a d e : V} {r s t p q w : α → ℝ} {x y z : ℝ}

theorem Near.adjust {f g l m : α → ℝ} (h : Near ℱ b f g x)
    (j : ∀ᶠ i in ℱ, f i = l i) (k : ∀ᶠ i in ℱ, g i = m i) : Near ℱ b l m x := by
  obtain ⟨K,u,z⟩ := h.bound
  refine ⟨h.left.congr' j,h.right.congr' k,K,u,?_⟩
  filter_upwards [j,k,z] with i a c w
  rw [←a,←c]
  exact w

theorem Close.adjust (h : Close ℱ b A B a) (j : ∀ᶠ i in ℱ, A i = C i)
    (k : ∀ᶠ i in ℱ, B i = D i) : Close ℱ b C D a :=
  ⟨h.x.adjust (j.mono fun _ u => congrArg Prod.fst u) (k.mono fun _ u => congrArg Prod.fst u),
   h.y.adjust (j.mono fun _ u => congrArg (fun x : V => x.2.1) u)
     (k.mono fun _ u => congrArg (fun x : V => x.2.1) u),
   h.z.adjust (j.mono fun _ u => congrArg (fun x : V => x.2.2) u)
     (k.mono fun _ u => congrArg (fun x : V => x.2.2) u)⟩

theorem Close.cramer (g : Close ℱ b A D a) (h : Close ℱ b B E d) (j : Close ℱ b C F e)
    (k : Near ℱ b r p x) (l : Near ℱ b s q y) (m : Near ℱ b t w z)
    (n : Spatial.dot a (Spatial.cross d e) ≠ 0) :
    Close ℱ b (fun i => Still.meet (A i) (B i) (C i) (r i) (s i) (t i))
      (fun i => Still.meet (D i) (E i) (F i) (p i) (q i) (w i))
      (Still.meet a d e x y z) :=
  ((((h.cross j).smul k).add ((j.cross g).smul l)).add ((g.cross h).smul m)).smul
    ((g.dot (h.cross j)).inv n)

theorem Close.on_cramer (g : Close ℱ b A D a) (h : Close ℱ b B E d) (j : Close ℱ b C F e)
    (k : Near ℱ b r p x) (l : Near ℱ b s q y) (m : Near ℱ b t w z)
    (n : Spatial.dot a (Spatial.cross d e) ≠ 0) {K : α → V}
    (a₀ : ∀ i, Spatial.dot (A i) (K i) = r i)
    (a₁ : ∀ i, Spatial.dot (B i) (K i) = s i)
    (a₂ : ∀ i, Spatial.dot (C i) (K i) = t i) :
    Close ℱ b K (fun i => Still.meet (D i) (E i) (F i) (p i) (q i) (w i))
      (Still.meet a d e x y z) := by
  apply (g.cramer h j k l m n).adjust _ (Eventually.of_forall fun _ => rfl)
  filter_upwards [(g.dot (h.cross j)).left.eventually (isOpen_ne.mem_nhds n)] with i det
  exact Still.inter det (a₀ i) (a₁ i) (a₂ i)

end
end Bloom.Plan.MeshCert.Accuracy
