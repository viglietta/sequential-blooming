import Blooming.EmitPlaneProbe

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Compact.Emit
open Target (PointQ)
open Cert.Ref.Axes (Group)
noncomputable section

theorem K_pos (v : Fixed) : 1 ≤ Logic.K (register v) :=
  (graph v).positive.trans (graph v).bounded

private theorem price_bounds (v : Fixed) (i : Compact.Site v.m v.G.length) :
    (1:ℝ) ≤ (register v).weight i ∧ ((register v).weight i:ℝ) ≤ Logic.K (register v) := by
  have a : 1 ≤ (register v).weight i := Compact.weight_positive v.G v.a v.b i
  have b : (register v).weight i ≤ Logic.K (register v) := by
    rw [← sum_weights,list_spec]
    exact List.le_sum_of_mem (List.mem_map_of_mem (Compact.all_mem i))
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

theorem value_bounds (x : Hit) :
    1 ≤ (valueAt x:ℝ) ∧ (valueAt x:ℝ) ≤ Logic.K (register x.1) := by
  unfold valueAt
  cases atSite x <;> simp only [weight,Rat.cast_natCast]
  · exact price_bounds _ _
  · exact price_bounds _ _
  · exact price_bounds _ _
  exact ⟨by exact_mod_cast K_pos x.1,le_rfl⟩

theorem gap_pos (v : Fixed) : 0 < (spacing v : ℝ) := by
  rw [spacing]
  push_cast
  exact inv_pos.mpr (by exact_mod_cast Logic.H_pos (register v))

theorem M_ratio (v : Fixed) :
    (Logic.M (register v):ℝ) * spacing v = 10000 * (Logic.K (register v):ℝ) := by
  have h : 0 < (Logic.H (register v):ℝ) := by exact_mod_cast Logic.H_pos _
  rw [spacing]
  push_cast
  rw [mul_inv_eq_iff_eq_mul₀ h.ne',Scale.scale_H,Scale.scale_M]
  ring

theorem M_pos (v : Fixed) : 0 < (Logic.M (register v):ℝ) := by
  rw [Scale.scale_M]
  have : 0 < (Logic.K (register v) : ℝ) := by exact_mod_cast K_pos v
  positivity

theorem positive (x : Hit) : 0 < (price x : ℝ) := by
  unfold price
  split
  · exact lt_of_lt_of_le zero_lt_one (value_bounds x).1
  simpa using M_pos x.1

private theorem fit_extra (x : Hit) (y : ℝ) (l : -1/4 ≤ y) (u : y ≤ 1/4) :
    0 ≤ ((valueAt x:ℝ)+y) * (Logic.M (register x.1):ℝ)⁻¹ ∧
    ((valueAt x:ℝ)+y) * (Logic.M (register x.1):ℝ)⁻¹ ≤ spacing x.1 / (2500:ℝ) := by
  have a := value_bounds x
  have p := M_pos x.1
  refine ⟨mul_nonneg (by linarith only [a,l]) (inv_pos.mpr p).le,?_⟩
  rw [← div_eq_mul_inv,div_le_div_iff₀ p (by norm_num),mul_comm _ (Logic.M _:ℝ),M_ratio]
  linarith only [a,u]

theorem limits_l (x : Hit) :
    0 ≤ (extraL x : ℝ) ∧ (extraL x:ℝ) ≤ spacing x.1 / (2500:ℝ) := by
  rw [extraL]
  split
  · simp
    linarith only [gap_pos x.1]
  split <;> push_cast <;> exact fit_extra x _ (by norm_num) (by norm_num)

theorem limits_u (x : Hit) :
    0 ≤ (extraU x : ℝ) ∧ (extraU x:ℝ) ≤ spacing x.1 / (2500:ℝ) := by
  rw [extraU]
  split
  · simp
    linarith only [gap_pos x.1]
  split <;> push_cast <;> simp only [sub_eq_add_neg] <;>
    exact fit_extra x _ (by norm_num) (by norm_num)

theorem tiny (v : Fixed) : (spacing v:ℝ) ≤ 1/10000 := by
  rw [spacing]
  push_cast
  rw [Scale.scale_H,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    have h : 1 ≤ ((Logic.N (register v):ℝ)+1)^2 := one_le_pow₀ (by simp)
    linarith)

theorem rise_limits (x : Hit) :
    0 ≤ (rise x:ℝ) ∧ (rise x:ℝ) ≤ 1/10000 := by
  rw [rise]
  push_cast
  have a := gap_pos x.1
  refine ⟨by positivity,?_⟩
  rw [spacing]
  push_cast
  rw [Scale.scale_H,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
  have p : (x.2.val : ℝ) < Logic.N (register x.1) := by exact_mod_cast x.2.isLt
  nlinarith

theorem rise_gap (v : Fixed) (i j : Fin (size v)) (h : i < j) :
    (spacing v : ℝ) ≤ (rise ⟨v,j⟩:ℝ) - rise ⟨v,i⟩ := by
  have p : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  simp only [rise,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left p (gap_pos v).le]

open Cert.Ref.Axes (rank)

private theorem sorted (v : Fixed) :
    ((Pattern.slots (register v)).map fun s => rank (group (d:=v) s)).Pairwise (· ≤ ·) := by
  simp only [Pattern.slots,List.map_append,List.map_map,Function.comp_def,group,rank,
    List.map_cons,List.map_nil,List.map_const']
  simp [List.pairwise_append,List.pairwise_replicate]
  grind

theorem group_order (v : Fixed) (i j : Fin (size v)) (h : i < j) :
    rank (groupAt ⟨v,i⟩) < rank (groupAt ⟨v,j⟩) ∨ groupAt ⟨v,i⟩ = groupAt ⟨v,j⟩ := by
  have g := List.pairwise_iff_getElem.mp (sorted v) i.val j.val
    (by simp [Pattern.slots_length])
    (by simp [Pattern.slots_length]) h
  rw [List.getElem_map,List.getElem_map] at g
  change rank (groupAt ⟨v,i⟩) ≤ rank (groupAt ⟨v,j⟩) at g
  rcases g.eq_or_lt with p|q
  · right
    revert p
    cases groupAt ⟨v,i⟩ <;> cases groupAt ⟨v,j⟩ <;> simp [rank]
  exact .inl q

end
end Bloom.Plan.EmitPlane.Instrument
