import Blooming.Realize

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

open Cert.Ref.Panel (U)
variable {n : Nat}

def swing (d : Solid n) (i : Fin n) :=
  mag (d.plane i.succ - d.plane (d.tree.parent i))

def variation (d : Solid n) (l : List (Fin n)) := (l.map (swing d)).sum

theorem vector_bound {a b : V} (ha : Spatial.sq a = 1) (hb : Spatial.sq b = 1)
    (h : mag (a-b) ≤ 1) : mag (vector a b) ≤ mag (a-b) := by
  have e : mag (a-b)^2 = Spatial.sq a + Spatial.sq b - 2*dot a b := by
    rw [mag_sq]
    simp [Spatial.sq,dot]
    ring
  have p : 1 ≤ 1+dot a b := by nlinarith only [mag_nn (a-b),h,e,ha,hb]
  have s : 0 < 1+dot a b := zero_lt_one.trans_le p
  have u : mag (cross a b) ≤ mag (a-b) := by
    have t := mag_cross (a-b) b
    have c : cross (a-b) b = cross a b := by ext <;> simp [cross] <;> ring
    rwa [c,mag_unit hb,mul_one] at t
  rw [vector,mag_scale (inv_pos.mpr s)]
  exact (mul_le_of_le_one_left (mag_nn _) (inv_le_one_of_one_le₀ p)).trans u

theorem variation_nn (d : Solid n) (l : List (Fin n)) : 0 ≤ variation d l := by
  unfold variation
  apply List.sum_nonneg
  intro _ m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact mag_nn _

theorem pay {d : Solid n} {M : ℝ} (space : ∀ x, d.contains x → mag x ≤ M)
    (input : d.Input) (l : List (Fin n)) (small : variation d l ≤ 1) :
    budget d l ≤ 2*(1+M)*variation d l := by
  induction l with
  | nil => simp [variation,budget]
  | cons i l ih =>
    change swing d i + variation d l ≤ 1 at small
    have p : 0 ≤ swing d i := mag_nn _
    have e : mag (d.hinge i).w ≤ swing d i := vector_bound (d.unit _) (d.unit _)
      ((le_add_of_nonneg_right (variation_nn d l)).trans small)
    obtain ⟨_,_,u⟩ := input.hinges i
    have b : mag (d.hinge i).origin ≤ M := space _ (u _ (.inl rfl)).1.1
    change cost (d.hinge i) + budget d l ≤ 2*(1+M)*(swing d i + variation d l)
    rw [mul_add]
    refine add_le_add ?_ (ih ((le_add_of_nonneg_left p).trans small))
    have h := mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))
      (add_le_add (le_refl (1:ℝ)) b) (add_nonneg zero_le_one (mag_nn _)) (by positivity)
    unfold cost
    exact h.trans_eq (by ring)

def Tight (ℱ : Filter α) (F : α → Data) :=
  ∃ M, ∀ᶠ i in ℱ, ∀ x, (F i).body.contains x → mag x ≤ M

def FlatTail (ℱ : Filter α) (F : α → Data) :=
  Tendsto (fun i => variation (F i).body (F i).tail) ℱ (𝓝 0)

theorem Tight.shrinks (g : Tight ℱ F) (t : FlatTail ℱ F) :
    Tendsto (fun i => budget (F i).body (F i).tail) ℱ (𝓝 0) := by
  obtain ⟨M,h⟩ := g
  unfold FlatTail at t
  have u := t.const_mul (2*(1+M))
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun i => (F i).cost_nn) ?_
  filter_upwards [h,t.eventually (gt_mem_nhds zero_lt_one)] with i a b
  exact pay a (F i).table.input _ b.le

end
end Bloom.Realize
