import Blooming.RealizeFans

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

def spinePrefix := [Flag.P,.R,.C]

theorem turn_c (box : Cert.Brackets bounds v) (k : Fin 5) (p : V) :
    refAct v (tower k).setting .c p = turn (arm v) (reachTurn v k) p := by
  let o := pt v (node (anchor .c))
  let t := refTime v (tower k).setting .c
  change o-pt v O + turn (W v .c) t (p-(o-pt v O)) = _
  have a : turn (W v .c) t (pt v O-o) = pt v O-o := Spatial.axis _ _ (Panel.pivot box .c (.inr rfl)) _
  rw [sub_eq_add_neg p,neg_sub,turn_plus,a,add_comm (o-_),add_assoc,sub_add_sub_cancel,
    sub_self,add_zero,Panel.W_c box,turn_scale]
  rfl

theorem corner_place (box : Cert.Brackets bounds v) (k : Fin 5) (j : Nat) :
    delta v (cornerAt k j) =
      (reducePath spinePrefix).foldr (refAct v (tower k).setting)
        (turn (arm v) (reachTurn v k) (atCorner v j)) := by
  change delta v (event (tower k).setting
    (event (tower k).setting (event (tower k).setting (corner j) .c) .C) .P) = _
  rw [apply_event,apply_event,apply_event,turn_c box]
  rfl

namespace Fan
variable (h : Fan ℱ F v)
include h

theorem travel (box : Cert.Brackets bounds v) {z : Flag → ℝ} {k : Fin 5}
    (r : Reaches v k (z .V) (z .Q))
    (e : ∀ l ∈ spinePrefix, l ≠ .R → z l = refTime v (tower k).setting (oldFace l))
    {j : Nat} (m : j ∈ patchIds k) :
    Tendsto (fun i => (F i).follow z (Pattern.fixedRoute .Q) ((F i).node j))
      ℱ (𝓝 (delta v (cornerAt k j))) := by
  rw [corner_place box,←replace_path _ _ e]
  exact h.fixed.travel z (l:=spinePrefix) (by decide) (h.split z r (h.point k m))

end Fan

theorem moving {z : Flag → ℝ} {k : Fin 5} {j : Nat} (m : j ∈ patchIds k)
    (u : Tendsto (fun i => budget (F i).body (F i).tail) ℱ (𝓝 0))
    {P : V} (a : Tendsto (fun i => (F i).node j) ℱ (𝓝 P)) {q : PhysicalTest.R3}
    {f : α → V} (w : Tendsto f ℱ (𝓝 (vec q)))
    (control : ∀ i s, Shows (F i) z s →
      dist ((F i).body.world s ((F i).face (branch k)) ((F i).node j)) (f i) ≤
      budget (F i).body (F i).tail * (1+mag ((F i).node j))) :
    Site ℱ F z (branch k) q := by
  intro ε pos
  have b : Tendsto (fun i => mag ((F i).node j)) ℱ (𝓝 (mag P)) := (tend_dot a a).sqrt
  have h1 : Tendsto (fun _ : α => (1:ℝ)) ℱ (𝓝 1) := tendsto_const_nhds
  have t := u.mul (h1.add b)
  rw [zero_mul] at t
  filter_upwards [t.eventually (gt_mem_nhds (half_pos pos)),
    Metric.tendsto_nhds.mp w _ (half_pos pos)] with i u l s a
  let y := (F i).body.world s ((F i).face (branch k)) ((F i).node j)
  have g : dist y (f i) < ε / 2 := (control i s a).trans_lt u
  refine ⟨asPoint y,⟨_,(F i).material k j m,rfl⟩,?_⟩
  change dist y (vec q) < ε
  exact (dist_triangle y (f i) (vec q)).trans_lt ((add_lt_add g l).trans_eq (add_halves ε))

namespace Fan
variable (h : Fan ℱ F v)
include h

theorem site (box : Cert.Brackets bounds v) {z : Flag → ℝ} {k : Fin 5}
    (r : Reaches v k (z .V) (z .Q))
    (e : ∀ l ∈ spinePrefix, l ≠ .R → z l = refTime v (tower k).setting (oldFace l))
    {j : Nat} (m : j ∈ patchIds k) :
    Site ℱ F z (branch k) (shift (pt v O) (Cert.Expr.point Cert.realRoot v (cornerAt k j))) := by
  exact moving m h.tail (h.point k m) (h.travel box r e m)
    (fun i _ p => (F i).tail_distance k p ((F i).node j))

end Fan
end
end Bloom.Realize
