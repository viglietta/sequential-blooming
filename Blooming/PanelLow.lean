import Blooming.PanelSight
namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
open Cert.Ref
open Compact.Emit (register)

namespace Contact
variable {x : Sample} {s : Fin (x.specimen.n+16) → Time}
open Realize.Skyline (TestPath)
open Cert.Ref.Panel (delta eval)
open Cert.Ref.Panel (pt U)
open Realize.Skyline (land z)
open Realize (chain_motion dist_le_mag child_one tend_dir unit_dir)

theorem throughout {β : α → Type} (base : ∀ i, β i) (P : ∀ i, β i → Prop)
    (h : ∀ s : ∀ i, β i, ∀ᶠ i in ℱ, P i (s i)) : ∀ᶠ i in ℱ, ∀ s, P i s := by
  classical
  have m : ∀ i, ∃ s, P i s → ∀ r, P i r := by
    intro i
    by_cases ok : ∀ r, P i r
    · exact ⟨base i,fun _ => ok⟩
    obtain ⟨r,e⟩ := not_forall.mp ok
    exact ⟨r,fun t => (e t).elim⟩
  choose u e using m
  exact (h u).mono fun i t => e i t

def residualA (x : Sample) (s : Fin (x.specimen.n+16) → Time) (k : Nat) :=
  dot (atW x s (x.specimen.body.plane (number W)) - atW x s 0)
    (x.specimen.follow (z false) (Realize.Skyline.pathOut (some .a)) (x.specimen.node k) -
    atW x s 0) - x.specimen.body.offset (number W)

theorem identityA (h : Realize.Shows x.specimen (z false) s) (k : Nat) :
    signedA x s k = residualA x s k := by
  rw [signedA,←at_image,checkAt,normalAt,sameW h,sameW h]
  have y := Realize.Skyline.exterior_route x.specimen h (j:=some .a) (by decide) (x.specimen.node k)
  change x.specimen.body.world s (headA x) _ = _ at y
  rw [y];rfl

theorem compareA {f g j : α → V} {p q r : V} {d : α → ℝ}
    (h : Tendsto f ℱ (𝓝 p)) (m : Tendsto g ℱ (𝓝 q)) (n : Tendsto j ℱ (𝓝 r))
    (b : Tendsto d ℱ (𝓝 0)) (e : dot (p-q) (r-q) < -1) :
    ∀ᶠ i in ℱ, dot (f i-g i) (j i-g i) - d i < -1 := by
  have a := (Realize.tend_dot (h.sub m) (n.sub m)).sub b
  rw [sub_zero] at a
  exact a.eventually (gt_mem_nhds e)

abbrev plays (x : Sample) := Fin (x.specimen.n+16) → Time

theorem fixed_spin (a : TestPath false) (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (u : ∀ i, plays (X i)) :
    Tendsto (fun i => atW (X i) (u i) ((X i).specimen.body.plane (number W))) ℱ
      (𝓝 (delta v (a.send risePt))) :=
  swing (P:=fun i => (X i).specimen.body.plane (number W)) (p:=risePt) a h box u
      (normalW h box)

theorem fixed_drop (a : TestPath false) (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (u : ∀ i, plays (X i)) :
    Tendsto (fun i => atW (X i) (u i) 0) ℱ (𝓝 (delta v (a.send O))) :=
  swing (P:=fun _ => 0) (p:=O) a h box u (by rw [delta,sub_self];exact tendsto_const_nhds)

theorem fixed_beam (a : TestPath false) (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {k : Nat} (e : k ∈ remains) (u : ∀ i, plays (X i)) :
    ∀ᶠ i in ℱ, residualA (X i) (u i) k < -1 := by
  have m : k ∈ rim (some .a) :=
    (by decide +kernel : ∀ n ∈ remains, n ∈ rim (some .a)) k e
  have q := Realize.Skyline.landing (mode:=false) (j:=some .a) (h.flight box) (by decide) (by decide) m
  exact compareA (fixed_spin a h box u) (fixed_drop a h box u) q (levelW h box) (shade_value a box k e)

theorem free_all {β : α → Type} (defaultVal : ∀ i, β i)
    (P : ∀ i, β i → Prop) (R S : ∀ i, β i → ℝ)
    (move : ∀ i s, P i s → S i s = R i s)
    (pass : ∀ u : ∀ i, β i, ∀ᶠ i in ℱ, R i (u i) < -1) :
    ∀ᶠ i in ℱ, ∀ s, P i s → S i s < -1 := by
  have m := throughout defaultVal (fun i s => R i s < -1) pass
  exact m.mono fun i r s hs => lt_of_eq_of_lt (move i s hs) (r s)

theorem fixed_side (a : TestPath false) (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {k : Nat} (e : k ∈ remains) :
    ∀ᶠ i in ℱ, ∀ s, Realize.Shows (X i).specimen (z false) s → signedA (X i) s k < -1 := by
  exact free_all (β:=fun i => plays (X i)) (fun _ _ => Spatial.time.start)
    (fun i s => Realize.Shows (X i).specimen (z false) s)
    (fun i s => residualA (X i) s k) (fun i s => signedA (X i) s k)
    (fun i s hs => identityA (x:=X i) (s:=s) hs k) (fixed_beam a h box e)

def FreeLow (x : Sample) := ∀ s, Realize.Shows x.specimen (z false) s →
  ∀ k ∈ remains, signedA x s k < -1

theorem low_enough (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, FreeLow (X i) := by
  let a : TestPath false := ⟨Realize.Skyline.step false,rfl⟩
  have b : ∀ᶠ i in ℱ, ∀ k ∈ remains, ∀ s,
      Realize.Shows (X i).specimen (z false) s → signedA (X i) s k < -1 :=
    members remains _ (fun _ e => fixed_side a h box e)
  exact b.mono fun _ j s e k m => j k m s e

theorem both_low (b : FreeLow x) (u : Realize.Shows x.specimen (z false) s)
    (p : signedA x s 22 < 0) (q : signedA x s 23 < 0) : lowOK x s := by
  intro k e
  rcases edges k e with rfl|rfl|m
  · exact p
  · exact q
  exact (b s u k m).trans (by norm_num)

end Contact

end
end Bloom.Plan.MeshCert
