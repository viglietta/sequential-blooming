import Blooming.CornerFinishScores

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}

theorem below_point {f : Pattern.Face (N x)} {y : V} (p : (body x).onFace (number f) y)
    (u : V) : ∃ k, kind f ∈ rows k ∧ dot u (sample x k) ≤ dot u y := by
  by_contra! bad
  have h := bound p (L:=fun t => dot u t-dot u y) ⟨u,-dot u y,fun _ => sub_eq_add_neg ..⟩
    (strict:=true) (fun k e => ⟨(sub_pos.mpr (bad k e)).le,fun _ => sub_pos.mpr (bad k e)⟩)
  exact (sub_pos.mp (h.2 rfl)).false

theorem least {f : Pattern.Face (N x)} {y : V} (p : (body x).onFace (number f) y)
    {L : V → ℝ} (u : Linear L) :
    ∃ k, kind f ∈ rows k ∧ L (sample x k) ≤ L y := by
  obtain ⟨v,c,r⟩ := u
  obtain ⟨k,e,l⟩ := below_point p v
  refine ⟨k,e,?_⟩
  rw [r,r]
  exact add_le_add_left l c

theorem unique_min {f : Pattern.Face (N x)} {y o : V}
    (p : (body x).onFace (number f) y) {L : V → ℝ} (u : Linear L)
    (test : ∀ k, kind f ∈ rows k → L y < L (sample x k) ∨ sample x k = o ∧ L y ≤ L o) :
    y = o := by
  let delta (z : V) := dot (y-o) z
  have a : Linear delta := ⟨_,0,fun _ => (add_zero _).symm⟩
  by_contra b
  have d : delta o < delta y := by
    have t : 0 < Spatial.sq (y-o) :=
      lt_of_le_of_ne (Spatial.nonneg _) (fun e => b (sub_eq_zero.mp (sq_zero e.symm)))
    exact sub_pos.mp ((dot_minus (y-o) y o) ▸ t)
  have q (k : Token) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      kind f ∈ rows k → L y-t*delta y < L (sample x k)-t*delta (sample x k) := by
    by_cases e : kind f ∈ rows k
    · rcases test k e with h|⟨g,l⟩
      · have m : Continuous (fun t => L (sample x k)-t*delta (sample x k) -
            (L y-t*delta y)) := by fun_prop
        have c := (m.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
        have z : 0 < L (sample x k)-0*delta (sample x k) - (L y-0*delta y) := by
          simpa using h
        exact (c.eventually (lt_mem_nhds z)).mono fun _ v _ => sub_pos.mp v
      · filter_upwards [self_mem_nhdsWithin] with t m _
        rw [g]
        linarith only [l,mul_lt_mul_of_pos_left d m]
    exact Eventually.of_forall fun _ r => (e r).elim
  obtain ⟨t,z⟩ := (eventually_all.mpr q).exists
  obtain ⟨k,e,l⟩ := least p (u.minus (a.scale t))
  exact (z k e).not_ge l

end Finish
end
end Bloom.Plan.MeshCert
