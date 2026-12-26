import Blooming.RealizeLimit

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial PhysicalTest Filter Topology

def Shows (D : Data) (z : Flag → ℝ) (s : Fin (D.n+16) → Time) :=
  ∀ j, (s (D.index j)).val = z j

def Block (D : Data) (z : Flag → ℝ) :=
  ∀ s, Shows D z s → ¬ D.body.motion.Clear s

def Site {α : Type} (ℱ : Filter α) (F : α → Data) (z : Flag → ℝ) (j : Flag) (p : R3) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in ℱ, ∀ s, Shows (F i) z s →
    Close (F i).body s ((F i).face j) ε p

variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

theorem block {src dst : Flag} {z : Flag → ℝ} (ne : src ≠ dst)
    {r : Cert.Row ℝ} (h : r.Transverse)
    (x : Site ℱ F z src r.x) (y : Site ℱ F z src r.y)
    (g : ∀ p ∈ vertices r, Site ℱ F z dst p) : ∀ᶠ i in ℱ, Block (F i) z := by
  obtain ⟨ε,pos,u⟩ := stable h
  have t := members (vertices r)
    (fun p i => ∀ s, Shows (F i) z s → Close (F i).body s ((F i).face dst) ε p)
    (fun p m => g p m ε pos)
  filter_upwards [x ε pos,y ε pos,t] with i a b c s e
  have sep : (F i).face src ≠ (F i).face dst := by simp [Data.face,Data.index,ne]
  have h' : Samples (F i).body s ((F i).face src) ((F i).face dst) ε r :=
    ⟨sep,a s e,b s e,fun p m => c p m s e⟩
  obtain ⟨p,k,l⟩ := assemble h'
  exact collision (F i).table.input k (u p l)

theorem site_of_ground {j : Flag} {z : Flag → ℝ} {p : R3}
    (u : j ≠ .guard) {x : α → V} (a : ∀ i, (F i).body.onFace ((F i).face j) (x i))
    (e : Tendsto (fun i => (F i).follow z (Pattern.fixedRoute j) (x i)) ℱ (𝓝 (vec p))) :
    Site ℱ F z j p := by
  intro ε pos
  filter_upwards [Metric.tendsto_nhds.mp e ε pos] with i l s h
  let y := (F i).follow z (Pattern.fixedRoute j) (x i)
  exact ⟨asPoint y,⟨_,a i,(F i).on_route s z h j u _⟩,l⟩

open Cert.Ref
open Cert.Ref.Panel (pt delta relative)

theorem Limit.site (h : Limit ℱ F v) {j : Face} (a : RouteOK j)
    {z : Flag → ℝ} {st : Cert.Ref.Pose}
    (e : ∀ l ∈ route j, l ≠ .R → z l = refTime v st (oldFace l))
    {k : Nat} (ok : valid j k) :
    Site ℱ F z (tag j) (shift (pt v O) (Cert.Expr.point Cert.realRoot v (place st j k))) := by
  have m : tag j ≠ .guard := by cases j <;> decide
  apply site_of_ground (x:=fun i => (F i).node k) m
    (fun i => support (F i) ok.2)
  have g := h.travel z a.2 (h.corners k ok.1)
  rw [replace_path _ _ e,a.1,←placement] at g
  exact g

end
end Bloom.Realize
