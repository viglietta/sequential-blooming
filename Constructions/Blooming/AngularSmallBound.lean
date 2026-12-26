import Blooming.AngularSmallRadius

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}
variable {a : Axes} {δ : ℝ}

theorem costBound (s : r.Signs) (i : Fin (n+16)) {k : ℝ}
    (u : mag (s.body.pin i) ≤ 6728) (h : mag (s.body.hinge i).w ≤ k) :
    cost (s.body.hinge i) ≤ 14000*k := by
  have p := (mag_nn _).trans h
  calc
    _ ≤ 2*k*(1+6728) := mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
      (add_le_add le_rfl u) (add_nonneg zero_le_one (mag_nn _)) (by positivity)
    _ ≤ _ := by linarith only [p]

theorem Graph.budget (e : Graph a r f δ κ) (s : r.Signs) (d : Sound a) (u : f.Small δ κ)
    (k : κ ≤ 1/16) :
    Realize.budget (data s).body (data s).tail ≤ 113000 * κ := by
  have m := u.budget.trans (div_le_div_of_nonneg_right u.one (by norm_num))
  have sum (j : Nat) (h : j ≤ n) :
      Realize.budget s.body ((Pattern.segment j h).map idx) ≤ 168000 * Mesh.sumTo f.β j := by
    induction j with
    | zero => simp [Pattern.segment,Realize.budget,Mesh.sumTo]
    | succ j ih =>
      let i : Fin n := ⟨j,h⟩
      have q := costBound s _ (e.pin s d u i) (ordinary s e.strip m i)
      have b := ih (Nat.le_of_succ_le h)
      rw [Pattern.segment,List.map_append,List.map_singleton]
      rw [Mesh.sumTo,dite_eq_left (show j < n from h)]
      simp only [Realize.budget,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
      refine le_trans (add_le_add b q) ?_
      dsimp only [i]
      exact le_of_eq (by ring)
  have g := costBound s _ (e.last s d u) (Bloom.Angular.Fan.guard s e.strip m u.pos k)
  change Realize.budget s.body (((Pattern.segment (n:=n) n le_rfl) ++ [Sum.inl Trace.Flag.guard]).map idx) ≤ _
  rw [List.map_append,List.map_singleton]
  simp only [Realize.budget,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
  refine le_trans (add_le_add (sum n le_rfl) g) ?_
  change 168000 * f.mass + 14000 * (8 * κ) ≤ _
  linarith only [u.pos,u.budget]

open Filter Topology
variable {α : Type} {ℱ : Filter α} {F : α → Realize.Data} {t : α → ℝ}

theorem limit (q : Tendsto t ℱ (𝓝 0))
    (panels : ∀ᶠ x in ℱ, ∃ n : Nat, ∃ r : Raw n, ∃ s : r.Signs,
      ∃ f : Mesh.Frame n, ∃ a : Axes, ∃ δ, F x = data s ∧
        Graph a r f δ (Scale.kappa (t x)) ∧ f.Small δ (Scale.kappa (t x)) ∧ Sound a) :
    Tendsto (fun x => Realize.budget (F x).body (F x).tail) ℱ (𝓝 0) := by
  have y : Tendsto (fun x => Scale.kappa (t x)) ℱ (𝓝 0) := by
    simpa [Scale.kappa] using q.pow 3
  have u : Tendsto (fun x => 113000 * Scale.kappa (t x)) ℱ (𝓝 0) := by
    simpa using y.const_mul (113000:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun x => (F x).cost_nn) ?_
  filter_upwards [panels,y.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
    with x h k
  obtain ⟨n,r,s,f,a,δ,m,e,z,p⟩ := h
  rw [m]
  exact e.budget s p z k.le

end
end Bloom.Angular.Fan
