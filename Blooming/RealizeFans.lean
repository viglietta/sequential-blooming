import Blooming.RealizeAngles
import Blooming.RealizeSpine

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

def atCorner (v : Point) (j : Nat) := delta v (corner j)
def scalar (j : Flag) (v : Point) := if j = .V then betaTurn v else smallTurn v

theorem corner26 (v : Point) : atCorner v 26 = (750:ℝ) • arm v := by
  have e : pt v spine = arm v := by
    rw [spine,Panel.unit_pt,Panel.sub_pt,Panel.oldE,arm,Tangent.edge,Panel.unit_pt]
  change pt v O + (((750:Int):ℝ) • pt v spine) - pt v O = _
  rw [add_sub_cancel_left,e,Int.cast_ofNat]

theorem rotate_about {e : V} (p : V) (m t : ℝ) :
    (750:ℝ) • e + turn (m • e) t (p-(750:ℝ)•e) = turn e (t*m) p := by
  rw [turn_scale,←turn_diff,Spatial.axis _ ((750:ℝ) • e)
    (by rw [cross_smul,cross_self,smul_zero]),add_sub_cancel]

structure Fan (ℱ : Filter α) (F : α → Data) (v : Point) : Prop where
  fixed : Limit ℱ F v
  endpoints : ∀ j ∈ [26,27,28,29], Tendsto (fun i => (F i).node j) ℱ (𝓝 (atCorner v j))
  hinges : ∀ j : Flag, j = .V ∨ j = .Q →
    Tendsto (fun i => ((F i).body.hinge ((F i).index j)).w) ℱ (𝓝 (scalar j v • arm v))
  tail : Tendsto (fun i => budget (F i).body (F i).tail) ℱ (𝓝 0)

namespace Fan
variable (h : Fan ℱ F v)
include h

theorem step (z : Flag → ℝ) {j : Flag} (a : j = .V ∨ j = .Q) {p : α → V} {P : V}
    (e : Tendsto p ℱ (𝓝 P)) :
    Tendsto (fun i => (F i).actual z j (p i)) ℱ (𝓝 (turn (arm v) (z j*scalar j v) P)) := by
  simp only [Data.at_fan _ z j a]
  have q := h.endpoints 26 (by simp)
  rw [corner26] at q
  have l := q.add (rotation (h.hinges j a) (z j) (e.sub q))
  rw [rotate_about] at l
  exact l

theorem split (z : Flag → ℝ) {k : Fin 5} (r : Reaches v k (z .V) (z .Q))
    {p : α → V} {P : V} (e : Tendsto p ℱ (𝓝 P)) :
    Tendsto (fun i => (F i).actual z .V ((F i).actual z .Q (p i))) ℱ
      (𝓝 (turn (arm v) (reachTurn v k) P)) := by
  rw [←r P]
  exact h.step z (.inl rfl) (h.step z (.inr rfl) e)

theorem point (k : Fin 5) {j : Nat} (m : j ∈ patchIds k) :
    Tendsto (fun i => (F i).node j) ℱ (𝓝 (atCorner v j)) := by
  by_cases a : k = 0
  · simp only [patchIds,left,right,upper,lower,ite_eq_left a,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact h.endpoints 26 (by simp)
    · exact h.endpoints 28 (by simp)
    · exact h.fixed.corners 14 (by decide)
    · exact h.endpoints 27 (by simp)
  · simp only [patchIds,left,right,upper,lower,ite_eq_right a,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact h.fixed.corners 6 (by decide)
    · exact h.fixed.corners 4 (by decide)
    · exact h.endpoints 28 (by simp)
    · exact h.endpoints 29 (by simp)

end Fan
end
end Bloom.Realize
