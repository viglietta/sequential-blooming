import Blooming.PhysicalTestBarrier
import Blooming.PhysicalTestBand
import Blooming.MeshOuter

namespace Bloom.PhysicalTest
noncomputable section

theorem ranges : ∀ k : Fin 5,
    (k = 0 → (tower k).hi ≤ 562) ∧ (k ≠ 0 → 1152 ≤ (tower k).lo) ∧
      (tower k).hi ≤ 2269 := by decide +kernel

variable {v : Point} {τ : ℝ} {k : Fin 5} {x : R3} {r d : ℝ}

private theorem gap {z : ℝ} {l u : ℤ} (p : (l:ℝ) < z ∧ z < (u:ℝ))
    (e : |r-z| ≤ 200) (h : (k = 0 → u ≤ 562) ∧ (k ≠ 0 → 1152 ≤ l) ∧ u ≤ 2269) :
    (k = 0 → r ≤ 788) ∧ (k ≠ 0 → 832 ≤ r) ∧ r ≤ 4000 := by
  obtain ⟨lo,hi⟩ := abs_le.mp e
  obtain ⟨a,b,c⟩ := h
  refine ⟨fun g => ?_,fun g => ?_,?_⟩
  · have t : (u : ℝ) ≤ 562 := by exact_mod_cast a g
    linarith only [p.2,t,hi]
  · have t : (1152:ℝ) ≤ l := by exact_mod_cast b g
    linarith only [p.1,t,lo]
  · have t : (u : ℝ) ≤ 2269 := by exact_mod_cast c
    linarith only [p.2,t,hi]

theorem radial_gap (h : Band v τ (tower k))
    (m : x ∈ vertices (patch (window v (tower k)).row τ))
    (e : |r - radial (window v (tower k)) x| ≤ 200) :
    (k = 0 → r ≤ 788) ∧ (k ≠ 0 → 832 ≤ r) ∧ r ≤ 4000 :=
  gap (h x m) e (ranges k)

theorem target_piece {n : Nat} {f : Mesh.Frame n} {a κ : ℝ} (s : f.Small a κ)
    (h : Band v τ (tower k)) (m : x ∈ vertices (patch (window v (tower k)).row τ))
    (e : |r - radial (window v (tower k)) x| ≤ 200)
    (p : 0 ≤ d) (q : d ≤ 3000) :
    (k = 0 → f.Unique 0 r d ∧ f.height 0 r d < f.guard κ r d) ∧
      (k ≠ 0 → ∀ j ≤ n, f.guard κ r d < f.height j r d) := by
  obtain ⟨l,u,w⟩ := radial_gap h m e
  exact ⟨fun g => s.before (l g) p,fun g => s.beyond (u g) w (by rwa [abs_of_nonneg p])⟩

end
end Bloom.PhysicalTest
