import Blooming.RealizeNominal

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial PhysicalTest
open Cert.Ref

def pulse (σ : Settings) (i : Flag) (p : ℝ) (j : Flag) :=
  if j = i then p else if σ j then 1 else 0

def moment (σ : Settings) (i : Flag) (w : Time) : Time :=
  if σ i then time.rev w else w

def Data.setting (D : Data) (x : Bloom.Pose (D.n+16)) (j : Flag) := x (D.index j)

theorem signal (D : Data) (x : Bloom.Pose (D.n+16)) (i j : Flag) (w : Time) :
    (time.sweep x (D.index i) (moment (D.setting x) i w) (D.index j)).val =
      pulse (D.setting x) i w.val j := by
  by_cases h : j = i
  · subst j
    cases g : x (D.index i) <;> simp [pulse,Clock.sweep,moment,Data.setting,g,time.inv]
  · have e : D.index j ≠ D.index i := by simp [Data.index,h]
    cases g : x (D.index j) <;> simp [pulse,Clock.sweep,Clock.rest,h,e,Data.setting,g,time]

theorem ratio_ok {r : Test} (m : r ∈ tests) :
    0 ≤ (r.p:ℝ)/r.q ∧ (r.p:ℝ)/r.q ≤ 1 := by
  obtain ⟨_,l,u,_⟩ := table r m
  have a : 0 < (r.p:ℝ) := by exact_mod_cast l
  have b : (r.p:ℝ) < r.q := by exact_mod_cast u
  exact ⟨div_nonneg a.le (a.trans b).le,(div_le_one (a.trans b)).mpr b.le⟩

theorem pulse_time {σ : Settings} {i : Flag} (v : Point) {r : Test} {f : Face}
    (h : r.applies σ i = true) (a : Align r f) (j : Flag) (m : j ∈ route f)
    (ne : j ≠ .R) : pulse σ i ((r.p:ℝ)/r.q) j = refTime v r.setting (oldFace j) := by
  rcases applies h a m ne with ⟨d,e⟩|⟨d,e,w⟩
  · simp only [pulse,ite_eq_left e,refTime,Test.setting,ite_eq_left d]
    change _ = ((r.p:ℤ):ℝ)/((r.q:ℤ):ℝ)
    push_cast
    rfl
  · simp only [pulse,ite_eq_right e,w,refTime,Test.setting,ite_eq_right d]
    by_cases p : oldFace j ∈ r.flat
    · simp only [ite_eq_left p,decide_eq_true p,ite_true]
      exact Int.cast_one.symm
    · simp only [ite_eq_right p,decide_eq_false p,Bool.false_eq_true,ite_false]

end
end Bloom.Realize
