import Blooming.RealizeNominal

namespace Bloom.Realize
noncomputable section
open Trace (Flag)
open Filter Topology Spatial
open PhysicalTest (Point)
open Cert.Ref.Panel (relative)

namespace Data
variable (D : Data)

def actual (z : Flag → ℝ) (j : Flag) := (D.body.hinge (D.index j)).act (z j)
def follow (z : Flag → ℝ) (l : List Flag) (p : V) := l.foldr (D.actual z) p

theorem at_pivot (z : Flag → ℝ) (j : Flag) (a : used j) (p : V) :
    D.actual z j p = D.node (pivot j) +
      turn (D.body.hinge (D.index j)).w (z j) (p - D.node (pivot j)) := by
  have e := fixed D j a (z j)
  rw [actual]
  conv => rhs;lhs;rw [← e]
  rw [Hinge.act,Hinge.act,add_assoc]
  congr 1
  rw [←turn_plus,add_comm (D.node (pivot j) - _),sub_add_sub_cancel]

theorem on_route (s : Fin (D.n+16) → Time) (z : Flag → ℝ)
    (e : ∀ j, (s (D.index j)).val = z j)
    (j : Flag) (u : j ≠ .guard) (p : V) :
    D.body.world s (D.face j) p = D.follow z (Pattern.fixedRoute j) p := by
  change D.body.action.place _ (D.body.tree.path (Pattern.number (Pattern.label j))) _ = _
  rw [D.table.fixed,Pattern.tree_path,Pattern.label,Pattern.route,ite_eq_right u]
  generalize Pattern.fixedRoute j = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    change (D.body.hinge (D.index k)).act (s (D.index k)).val
      (D.body.action.place s _ p) = D.actual z k (D.follow z l p)
    rw [e,ih];rfl

end Data

variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}
structure Limit (ℱ : Filter α) (F : α → Data) (v : Point) : Prop where
  corners : ∀ k < 24, Tendsto (fun i => (F i).node k) ℱ (𝓝 (relative v k))
  split : Tendsto (fun i => (F i).node 24) ℱ (𝓝 (relative v 17))
  axes : ∀ j, used j →
    Tendsto (fun i => ((F i).body.hinge ((F i).index j)).w) ℱ (𝓝 (axisLimit v j))

def around (t : ℝ) (u : V × V) := turn u.1 t u.2

theorem continuous_around (t : ℝ) : Continuous (around t) := by
  have dn (p : V × V) : denom p.1 t ≠ 0 := (denom_pos _ _).ne'
  have cd : Continuous (fun p : V × V => denom p.1 t) := by
    unfold denom Spatial.sq dot; fun_prop
  have a : Continuous (fun p : V × V => 2*t/denom p.1 t) :=
    Continuous.div continuous_const cd dn
  have b : Continuous (fun p : V × V => 2*t^2/denom p.1 t) :=
    Continuous.div continuous_const cd dn
  have h : Continuous (fun p : V × V => cross p.1 p.2) := by unfold cross;fun_prop
  have j : Continuous (fun p : V × V => cross p.1 (cross p.1 p.2)) := by
    unfold cross;fun_prop
  exact (continuous_snd.add (a.smul h)).add (b.smul j)

theorem rotation {w p : α → V} {W P : V} (a : Tendsto w ℱ (𝓝 W)) (t : ℝ)
    (b : Tendsto p ℱ (𝓝 P)) : Tendsto (fun i => turn (w i) t (p i)) ℱ (𝓝 (turn W t P)) := by
  have h := ((continuous_around t).tendsto (W,P)).comp (a.prodMk_nhds b)
  simp only [Function.comp_def] at h
  exact h

namespace Limit
variable (h : Limit ℱ F v)
include h

theorem pin (j : Flag) : Tendsto (fun i => (F i).node (pivot j)) ℱ (𝓝 (pinLimit v j)) := by
  by_cases e : j = .R
  · subst j;exact h.split
  rw [pinLimit,ite_eq_right e]
  exact h.corners _ ((axis_range j).resolve_left e)

theorem step (z : Flag → ℝ) {j : Flag} (a : used j) {p : α → V} {P : V}
    (e : Tendsto p ℱ (𝓝 P)) :
    Tendsto (fun i => (F i).actual z j (p i)) ℱ (𝓝 (fold v z j P)) := by
  simp only [Data.at_pivot _ z j a]
  exact (h.pin j).add (rotation (h.axes j a) (z j) (e.sub (h.pin j)))

theorem travel (z : Flag → ℝ) {l : List Flag} (u : ∀ j ∈ l, used j) {p : α → V} {P : V}
    (e : Tendsto p ℱ (𝓝 P)) :
    Tendsto (fun i => (F i).follow z l (p i)) ℱ (𝓝 (l.foldr (fold v z) P)) := by
  induction l with
  | nil => exact e
  | cons j l ih =>
    exact h.step z (u j List.mem_cons_self)
      (ih (fun k m => u k (List.mem_cons_of_mem _ m)))

end Limit
end
end Bloom.Realize
