import Blooming.CornerLegacyThin

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane Filter Topology
open Cert.Ref (bounds plane Plane node O base)
open Cert.Ref.Panel (relative U pt eval)
open Cert (realRoot)
open Realize (arm tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past

open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (transport_add transport_smul transport_sub)
variable {k : Fin 30}

theorem Limits.shift (s : Limits ℱ X v) {p : V} {d : ℝ}
    (q : ∀ x : Sample, dot (A₀ + (x.seed.η:ℝ) • p) (x.ptAt k.val) =
      2 + (x.seed.η:ℝ) * d) : Carries ℱ X v k (plane .A) := by
  have r := (tendsto_const_nhds (x:=A₀)).add (s.eta.smul (tendsto_const_nhds (x:=p)))
  have w := (s.eta.mul_const d).const_add 2
  rw [zero_smul,add_zero] at r
  rw [zero_mul,add_zero] at w
  exact mapA₀ ⟨_,r,w.congr' (Eventually.of_forall fun i => (q (X i)).symm)⟩

theorem Limits.E (s : Limits ℱ X v) (m : Uses k (some .E)) :
    Carries ℱ X v k (plane .A) := s.shift (atE m)

theorem Limits.G (s : Limits ℱ X v) (m : Uses k (some .G)) :
    Carries ℱ X v k (plane .A) := s.shift (atG m)

theorem shifted {p : V} {y : V} {t d : ℝ} (q : dot (A₀ + t • p) y = 2 + t*d) :
    dot A₀ y + t * dot p y = 2 + t*d := by
  rw [dot_swap,dot_plus,dot_right,dot_swap y p,dot_swap y A₀] at q
  exact q

theorem nonzero (x : Sample) : (x.seed.η:ℝ) ≠ 0 := by
  have q : 0 < (x.seed.t:ℝ) := x.profile.scale.pos
  simp only [Seed.η,Seed.κ,Rat.cast_mul]
  positivity

theorem carriesRidge (a : Uses k (some .A)) (m : Uses k (some .E)) :
    Carries ℱ X v k Cert.Ref.r := by
  apply mapr₀
  apply Law.ofEq
  intro i
  let x := X i
  have u := shifted (atE m x)
  rw [dot_left,atA a] at u
  apply mul_left_cancel₀ (nonzero x)
  change (x.seed.η:ℝ) * dot r₀ (x.ptAt k.val) = _
  linarith only [u]

theorem carriesS (a : Uses k (some .A)) (m : Uses k (some .G)) :
    Carries ℱ X v k Cert.Ref.s := by
  unfold Carries ByPlane
  rw [maps₀.2,maps₀.1]
  apply Law.ofEq
  intro i
  let x := X i
  have u := shifted (atG m x)
  rw [atA a] at u
  exact mul_left_cancel₀ (nonzero x) (add_left_cancel u)

theorem carriesT (m : Uses k (some .E)) (g : Uses k (some .G)) :
    Carries ℱ X v k Cert.Ref.t := by
  unfold Carries ByPlane
  rw [mapt₀.2,mapt₀.1]
  apply Law.ofEq
  intro i
  let x := X i
  have u := shifted (atE m x)
  have w := shifted (atG g x)
  rw [dot_left] at u
  apply mul_left_cancel₀ (nonzero x)
  change (x.seed.η:ℝ) * dot t₀ (x.ptAt k.val) = _
  rw [t₀,dot_swap,dot_minus,dot_right,dot_swap _ s₀,dot_swap _ r₀]
  linarith only [u,w]

end Past
end
end Bloom.Plan.MeshCert
