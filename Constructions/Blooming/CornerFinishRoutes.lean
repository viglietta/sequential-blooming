import Blooming.CornerFinishTravel
import Blooming.PanelOuter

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

abbrev Label := Option Flag
def kind : Pattern.Face n → Label
  | none => none
  | some (.inr _) => some .Q
  | some (.inl j) => if j = .guard then some .Q else some j

def steps : Label → List Flag
  | none => []
  | some j => fixedRoute j

def trace (v : PhysicalTest.Point) (z : Flag → ℝ) (a : Label) (y : V) :=
  (steps a).foldr (reference v z) y

open Realize (budget cost)
theorem budget_nonneg (d : Solid n) (l : List (Fin n)) : 0 ≤ budget d l := by
  unfold budget
  apply List.sum_nonneg
  intro a h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact mul_nonneg (mul_nonneg (by norm_num) (Realize.mag_nn _))
    (add_nonneg zero_le_one (Realize.mag_nn _))

theorem budget_le (d : Solid n) (l r : List (Fin n)) :
    budget d l ≤ budget d (l ++ r) := by
  rw [budget,budget,List.map_append,List.sum_append]
  exact le_add_of_nonneg_right (budget_nonneg _ _)

theorem segment_le (d : Data) (m : Nat) (h : m ≤ d.n) :
    budget d.body ((Pattern.segment m h).map idx) ≤ budget d.body d.tail := by
  have u (k : Nat) (hk : k ≤ d.n) (m : Nat) (hm : m ≤ k) :
      budget d.body ((Pattern.segment m (hm.trans hk)).map idx) ≤
        budget d.body ((Pattern.segment k hk).map idx) := by
    induction k generalizing m with
    | zero => have := Nat.eq_zero_of_le_zero hm; subst m; exact le_rfl
    | succ k ih =>
      rcases hm.eq_or_lt with rfl|lt
      · exact le_rfl
      rw [show Pattern.segment (k+1) hk = Pattern.segment k (by omega) ++ [.inr ⟨k,hk⟩] from rfl,List.map_append]
      exact (ih (by omega) m (by omega)).trans (budget_le ..)
  rw [Data.tail,List.map_append]
  exact (u _ le_rfl _ h).trans (budget_le ..)

theorem missing (d : Data) (j : Flag) (_h : j ≠ .guard) (m : Nat) (hm : m ≤ d.n) :
    d.index j ∉ (Pattern.segment m hm).map idx := by
  induction m with
  | zero => simp [Pattern.segment]
  | succ k ih =>
    simp only [Pattern.segment,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton,
      not_or]
    exact ⟨ih _,fun e => by cases idx_eq.mp e⟩

theorem track (d : Data) (f : Pattern.Face d.n) :
    ∃ l : List (Fin (d.n+16)),
      d.body.tree.path (number f) = (steps (kind f)).map d.index ++ l ∧
      budget d.body l ≤ budget d.body d.tail ∧
      ∀ j, j ≠ .guard → d.index j ∉ l := by
  rw [d.table.fixed,tree_path]
  have empty : budget d.body [] ≤ budget d.body d.tail := by
    simpa only [budget,List.map_nil,List.sum_nil] using d.cost_nn
  rcases f with _|⟨j|i⟩
  · exact ⟨[],rfl,empty,by simp⟩
  · by_cases u : j = .guard
    · subst j
      refine ⟨d.tail,?_,le_rfl,?_⟩
      · simp only [route,ite_true,spine,kind,steps,List.map_append,List.map_map,
          List.append_assoc,Data.tail]
        rfl
      intro j h
      rw [Data.tail,List.map_append,List.mem_append,List.map_singleton,List.mem_singleton,
        not_or]
      exact ⟨missing _ _ h _ _, fun e => h (Sum.inl.inj (idx_eq.mp e))⟩
    refine ⟨[],?_,empty,by simp⟩
    simp [route,kind,steps,u,Function.comp_def,Data.index]
  · refine ⟨(Pattern.segment (i.val+1) i.isLt).map idx,?_,segment_le d _ i.isLt,fun j h =>
      missing _ _ h _ _⟩
    simp [kind,steps,route,spine,Data.index,Function.comp_def]

theorem exposed (d : Data) (f : Pattern.Face d.n) (j : Flag) (h : j ≠ .guard) :
    d.index j ∈ d.body.tree.path (number f) ↔ j ∈ steps (kind f) := by
  obtain ⟨_,e,_,k⟩ := track d f
  rw [e,List.mem_append,or_iff_left (k j h)]
  simp [Data.index]

theorem distortion (d : Data) {s : Fin (d.n+16) → Time} (h : Shows d z s)
    (f : Pattern.Face d.n) (y : V) :
    dist (d.body.world s (number f) y) (d.follow z (steps (kind f)) y) ≤
      budget d.body d.tail * (1+mag y) := by
  have prefix_eq (l : List Flag) (a : V) :
      d.body.action.place s (l.map d.index) a = d.follow z l a := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (d.body.hinge (d.index j)).act (s (d.index j)).val
        (d.body.action.place s _ a) = d.actual z j (d.follow z l a)
      rw [h,ih]
      rfl
  obtain ⟨l,e,p,_⟩ := track d f
  rw [Solid.world,e,Action.append,prefix_eq]
  apply (Realize.dist_le_mag ..).trans
  rw [d.prefix_iso]
  exact (Realize.chain_motion ..).trans
    (mul_le_mul_of_nonneg_right p (add_nonneg zero_le_one (Realize.mag_nn _)))

end Finish
end
end Bloom.Plan.MeshCert
