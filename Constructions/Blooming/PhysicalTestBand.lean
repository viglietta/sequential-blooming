import Blooming.PhysicalTestTransfer

namespace Bloom.PhysicalTest
noncomputable section
open Spatial Filter Set Topology

def radial (w : Cert.Window ℝ) (p : R3) :=
  w.offset + Cert.V.dot w.direction (p-w.row.p)

def vertices (r : Cert.Row ℝ) := r.p :: r.q :: r.r :: r.tail

def Band (v : Point) (τ : ℝ) (b : Cert.Ref.Barrier) :=
  ∀ p ∈ vertices (patch (window v b).row τ),
    (b.lo : ℝ) < radial (window v b) p ∧ radial (window v b) p < (b.hi : ℝ)

private theorem together {X : Type} {f : Filter ℝ} (xs : List X)
    (P : X → ℝ → Prop) (h : ∀ x ∈ xs, ∀ᶠ u in f, P x u) :
    ∀ᶠ u in f, ∀ x ∈ xs, P x u := by
  induction xs with
  | nil => exact Eventually.of_forall (by simp)
  | cons x xs ih =>
    filter_upwards [h x List.mem_cons_self,ih (fun y m => h y (List.mem_cons_of_mem _ m))]
      with u a b y m
    rcases List.mem_cons.mp m with rfl|m
    · exact a
    · exact b y m

theorem radial_limit (w : Cert.Window ℝ) (p : R3) :
    Tendsto (fun t => radial w (reduce w.row.hit t p)) (𝓝 0) (𝓝 w.radial) := by
  let f (t : ℝ) := w.offset + dot (vec w.direction)
    (mix (vec w.row.hit) (vec p) t-vec w.row.p)
  have c : Continuous f := by unfold f dot mix;fun_prop
  have h : f 0 = w.radial := by
    simp only [f,mix,zero_smul,add_zero]
    rfl
  rw [← h]
  exact c.tendsto _

theorem radial_near (w : Cert.Window ℝ) (p : R3) {l u : ℝ}
    (low : l < w.radial) (high : w.radial < u) :
    ∀ᶠ t in 𝓝 (0:ℝ), radial w (reduce w.row.hit t p) ∈ Ioo l u :=
  (radial_limit w p).eventually (Ioo_mem_nhds low high)

variable {v : Point}

theorem radial_fits (w : Cert.Window ℝ) (l u : ℝ)
    (h : l < w.radial ∧ w.radial < u) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ p ∈ vertices (patch w.row τ),
      l < radial w p ∧ radial w p < u := by
  let P := fun p τ => radial w (reduce w.row.hit τ p) ∈ Ioo l u
  have lim : ∀ p ∈ vertices w.row, ∀ᶠ t in 𝓝 (0:ℝ), P p t := by
    intro p _
    exact radial_near w p h.1 h.2
  filter_upwards [together _ P lim] with τ good q a
  change q ∈ (vertices w.row).map (reduce w.row.hit τ) at a
  obtain ⟨p,e,rfl⟩ := List.mem_map.mp a
  exact good _ e

theorem inBand (box : Cert.Brackets Cert.Ref.bounds v)
    (b : Cert.Ref.Barrier) (m : b ∈ Cert.Ref.barriers) :
    ∀ᶠ τ in 𝓝 (0:ℝ), Band v τ b :=
  radial_fits (window v b) b.lo b.hi (Cert.Ref.barrier Cert.realRoot box b m).2.2

theorem localized (box : Cert.Brackets Cert.Ref.bounds v) :
    ∃ τ ε : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < ε ∧
      (∀ b ∈ Cert.Ref.barriers, Band v τ b) ∧ Radius v τ ε := by
  have good : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ b ∈ Cert.Ref.barriers, Band v τ b :=
    (together _ (fun b τ => Band v τ b) (inBand box)).filter_mono nhdsWithin_le_nhds
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ,ok,l,u⟩ := (good.and (small.and self_mem_nhdsWithin)).exists
  obtain ⟨ε,pos,rad⟩ := transfer box (τ:=τ) u
  exact ⟨τ,ε,u,l,pos,ok,rad⟩

end
end Bloom.PhysicalTest
