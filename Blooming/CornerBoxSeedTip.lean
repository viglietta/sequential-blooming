import Blooming.CornerBoxSeed

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane
open Angular.Fan (Window Profile)
open Mesh.Frame (Point)
variable {n : Nat} {b : Seed n}

namespace Probe

open Raw (qdot cast_dot)

def tipTest (b : Seed n) : Bool :=
  let t := b.row .T
  decide (0 ≤ qdot t.1 b.R ∧ qdot t.1 b.D ≤ 0 ∧ 0 ≤ qdot t.1 b.S ∧
    831 * qdot t.1 b.R < t.2 * qdot b.R b.R)

def splitTest (b : Seed n) : Bool :=
  decide (0 ≤ b.cScale ∧ b.cScale ≤ 1/1000 ∧
          0 ≤ b.pMix ∧ b.pMix ≤ 999/1000 ∧ 0 ≤ b.rMix ∧ b.rMix ≤ 999/1000)

theorem split_iff : splitTest b = true ↔ Split b := by
  have eq : Split b ↔
      (0 ≤ (b.cScale:ℝ) ∧ (b.cScale:ℝ) ≤ 1/1000) ∧
      (0 ≤ (b.pMix:ℝ) ∧ (b.pMix:ℝ) ≤ 999/1000) ∧
      (0 ≤ (b.rMix:ℝ) ∧ (b.rMix:ℝ) ≤ 999/1000) :=
    ⟨fun h => ⟨h.norm,h.left,h.right⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [eq,splitTest,decide_eq_true_eq]
  simp only [←Rat.cast_le (K:=ℝ),Rat.cast_zero,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,and_assoc]

theorem oriented (w : Window b) (h : tipTest b = true) : Cap w := by
  simp only [tipTest,decide_eq_true_eq] at h
  obtain ⟨x,y,z,t⟩ := h
  let v := real (b.row .T).1
  have r0 : 0 ≤ dot v w.axes.R := by
    rw [show dot v w.axes.R = _ from (cast_dot (b.row .T).1 b.R).symm]
    exact_mod_cast x
  have d0 : dot v w.axes.D ≤ 0 := by
    rw [show dot v w.axes.D = _ from (cast_dot (b.row .T).1 b.D).symm]
    exact_mod_cast y
  have s0 : 0 ≤ dot v w.axes.S := by
    rw [show dot v w.axes.S = _ from (cast_dot (b.row .T).1 b.S).symm]
    exact_mod_cast z
  have q0 : 831 * dot v w.axes.R < ((b.row .T).2:ℝ) * Spatial.sq w.axes.R := by
    rw [show dot v w.axes.R = _ from (cast_dot (b.row .T).1 b.R).symm,
      show Spatial.sq w.axes.R = _ from (cast_dot b.R b.R).symm]
    exact_mod_cast t
  intro r hr d hd s hs
  have ur : r ≤ 831 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> norm_num
  have ud : 0 ≤ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> norm_num
  have us : s ≤ 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> norm_num
  have e : 0 < Spatial.sq w.axes.S := by
    change 0 < Spatial.sq (real b.S)
    linarith only [w.lengths.2.2]
  have m : lift w.axes ⟨r,d,s⟩ =
      (r/Spatial.sq w.axes.R) • w.axes.R +
      (d/Spatial.sq w.axes.D) • w.axes.D +
      (s/Spatial.sq w.axes.S) • w.axes.S := by
    apply w.sound.chart_eq
    rw [fromChart _ w.sound.det]
    have a : dot w.axes.D w.axes.R = 0 := (dot_swap ..).trans w.ortho.1
    have c : dot w.axes.S w.axes.R = 0 := (dot_swap ..).trans w.ortho.2.1
    have h : dot w.axes.S w.axes.D = 0 := (dot_swap ..).trans w.ortho.2.2
    have g (v : V) : dot v v = Spatial.sq v := rfl
    simp only [chart,dot_plus,dot_right,w.ortho.1,w.ortho.2.1,w.ortho.2.2,a,c,h,g,
      mul_zero,add_zero,zero_add,div_mul_cancel₀ _ e.ne',div_mul_cancel₀ _ w.rpos.ne',
      div_mul_cancel₀ _ w.dpos.ne']
  change 0 < ((b.row .T).2:ℝ) - dot v _
  simp only [m,dot_plus,dot_right]
  have q : r / Spatial.sq w.axes.R * dot v w.axes.R < ((b.row .T).2:ℝ) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ w.rpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ur r0) q0
  linarith only [q,mul_nonpos_of_nonneg_of_nonpos (div_nonneg ud w.dpos.le) d0,
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg us e.le) s0]

open Compact.Emit
variable {v : Compact.Emit.Fixed} {u : Seed (Logic.N (register v))}

theorem direct (g : Profile v u) (split : splitTest u = true) (tip : tipTest u = true) :
    test u.planes = true ↔ u.planes.check = true :=
  (reduced g (split_iff.mp split) (oriented _ tip)).trans u.planes.check_iff.symm

end Probe
end
end Bloom.Plan.MeshCert
