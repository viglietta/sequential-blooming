import Blooming.EmitPlaneFour

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body)
open Cert.Ref.Panel (U pt delta)
open Realize (dist_le_mag chain_motion)
noncomputable section

variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

private theorem guard (d : Realize.Data) (s : Fin (d.n+16) → Time) (p : V) :
    d.body.world s (d.face .guard) p =
    d.body.action.place s (d.body.tree.path (d.face .Q)) (d.body.action.place s d.tail p) := by
  rw [Solid.world,d.guard_path,Action.append]

theorem tail_map (x : Sample) (s : Fin (dim x) → Time) (p : V) :
    mapW x.input (body x) s p = (body x).action.place s x.specimen.tail p := by
  apply ((body x).action.inject s ((body x).tree.path (origin x.input)) _ _).mp
  refine ((body x).common s (wall x.input) (origin x.input) p).trans ?_
  exact guard x.specimen s p

theorem Trend.towards (g : Trend ℱ c X v) (s : ∀ i, Fin (dim (X i)) → Time)
    {P : α → V} {p : V} (r : Tendsto P ℱ (𝓝 p)) :
    Tendsto (fun i => mapW (X i).input (body (X i)) (s i) (P i)) ℱ (𝓝 p) := by
  have m : Tendsto (fun i => mag (P i)) ℱ (𝓝 (mag p)) := (Realize.tend_dot r r).sqrt
  have e := (g.past.flight g.box).tail.mul (m.const_add 1)
  rw [zero_mul] at e
  have t : Tendsto (fun i => mapW (X i).input (body (X i)) (s i) (P i) - P i)
      ℱ (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e (fun _ => dist_nonneg) ?_
    intro i
    dsimp only
    rw [tail_map (X i) (s i) (P i)]
    apply (dist_le_mag ..).trans
    rw [sub_zero]
    exact chain_motion ..
  simpa using t.add r

theorem Trend.gain_limit (g : Trend ℱ c X v) (s : ∀ i, Fin (dim (X i)) → Time) :
    Tendsto (fun i => gain (X i).input (body (X i)) (s i) (X i).axes) ℱ (𝓝 (-1)) := by
  have w := Contact.normalW g.past g.box
  rw [delta,Contact.risePt,Cert.Ref.Panel.add_pt,add_sub_cancel_left] at w
  have n : Tendsto (fun i => (body (X i)).plane (wall (X i).input)) ℱ (𝓝 (U v .c)) := w
  have r := (g.towards s n).sub (g.towards s (tendsto_const_nhds (x:=(0:V))))
  have a := (Realize.tend_dot g.past.align.height r).neg
  rw [sub_zero,show dot (U v .c) (U v .c) = 1 from Realize.child_one g.box] at a
  exact a

theorem Trend.all_negative (g : Trend ℱ c X v) :
    ∀ᶠ i in ℱ, ∀ s, gain (X i).input (body (X i)) s (X i).axes < 0 :=
  Contact.throughout (fun _ _ => time.start) _ fun s =>
    (g.gain_limit s).eventually (gt_mem_nhds (by norm_num))

end
end Bloom.Plan.MeshCert.Accuracy
