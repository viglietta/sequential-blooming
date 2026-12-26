import Blooming.AngularSmallSenseQCost
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

open ReturnQ
open Trace (Compute)
namespace Trend
variable (h : Trend ℱ c X truth)
variable {r : ∀ i, stages (X i).input}
variable (k : ∀ i, Compute (Angular.Sense.flags (X i).input (r i)))

variable {t : α → Time}
open Scale
def sampleStep (x : Sample) (v : stages x.input) (t : Time) := time.sweep v (idxQ x) t

theorem previous {x : Sample} {v : stages x.input} (_b : Trace.Compute (Angular.Sense.flags x.input v))
    (t : Time) (j : Trace.Flag) (f : j ≠ .Q) :
    sampleStep x v t (x.specimen.index j) = time.rest v (x.specimen.index j) := by
  have l : x.specimen.index j ≠ idxQ x := by simp [idxQ,Data.index,f]
  exact ite_eq_right l

theorem partial_base {x : Sample} {v : stages x.input}
    (b : Trace.Compute (Angular.Sense.flags x.input v)) (t : Time) : Base x (sampleStep x v t) := by
  unfold Base
  rw [previous b _ _ (by decide),previous b _ _ (by decide)]
  exact (station_rest b).base

theorem off_center {x : Sample} {v : stages x.input}
    (b : Trace.Compute (Angular.Sense.flags x.input v)) (t : Time) (p : V) :
    viewQ x (sampleStep x v t) p = ((body x).hinge (idxC x)).act 1
      (x.specimen.node 26 + turn ((body x).hinge (idxQ x)).w (1-t.val) (p-x.specimen.node 26)) := by
  let u := sampleStep x v t
  let z := fun j => (u (x.specimen.index j)).val
  have e := x.specimen.on_route u z (fun _ => rfl) .Q (by decide) p
  have y := (station_rest (x:=x) b).view
  have same (j : Trace.Flag) (q : j ≠ .Q) : z j = (time.rest v (x.specimen.index j)).val :=
    congrArg Subtype.val (previous b t j q)
  have r : z .R = 0 := (same .R (by decide)).trans y.2.1
  have a : z .P = 0 := (same .P (by decide)).trans y.1
  have m : z .V = 0 := (same .V (by decide)).trans y.2.2.1
  have l : z .C = 1 := (same .C (by decide)).trans y.2.2.2.1
  have q : z .Q = 1-t.val := by
    have j : v (idxQ x) = true := b.2.2.2.2.1
    change (time.sweep v (idxQ x) t (idxQ x)).val = _
    unfold Clock.sweep
    split
    · rfl
    · contradiction
  simp only [Data.follow,Pattern.fixedRoute,List.foldr_cons,List.foldr_nil] at e
  rw [x.specimen.at_fan z .Q (.inr rfl)] at e
  simp only [Data.actual,a,r,m,l,q,Hinge.initial] at e
  exact e

theorem damp {b : α → ℝ} (h : Tendsto b ℱ (𝓝 0)) (z : ∀ i, (t i).val ≤ b i) :
    Near ℱ b (fun i => 1-(t i).val) (fun _ => 1) 1 := by
  have e := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => (t i).property.1) z
  have q := (tendsto_const_nhds (x:=(1:ℝ))).sub e
  rw [sub_zero] at q
  refine ⟨q,tendsto_const_nhds,1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,one_mul,abs_of_nonneg (t i).property.1]
  exact (z i).trans (le_abs_self _)

include h k

set_option maxHeartbeats 700000 in
theorem kicked [ℱ.NeBot] (z : ∀ i, (t i).val ≤ shift X i) {P : α → V} {p b : V}
    (g : Tendsto P ℱ (𝓝 p))
    (y : Close ℱ (shift X) (fun i => viewQ (X i) (time.rest (r i)) (P i)) (fun _ => b) b) :
    Close ℱ (shift X) (fun i => viewQ (X i) (sampleStep (X i) (r i) (t i)) (P i))
      (fun _ => b) b := by
  have node := (h.past.flight h.box).endpoints 26 (by decide)
  have a := Close.same (shift X) node
  have j := (Close.same (shift X) h.pin_q).smul (damp h.shift_zero z)
  have p := a.add (j.apply_turn ((Close.same _ g).sub a))
  have vC := (Close.same (shift X) h.pin_c).apply_turn p
  have v := by_close (j:=.C) (k:=.R) (by decide) rfl (fixedC (c:=c) (X:=X))
    h.fixedR (Panel.face_sign h.box).1.ne' (Close.const _ _ 0)
  have m := vC.add (Close.same _ v.left)
  have u (d : Hinge) (x : V) : turn d.w 1 x + d.act 1 0 = d.act 1 x := by
    simp only [Hinge.act,←turn_diff,show turn d.w 1 0 = 0 by ext <;> simp [turn,cross]]
    abel
  have r₁ := m.change (P:=fun i => viewQ (X i) (sampleStep (X i) (r i) (t i)) (P i))
    (Q:=fun i => viewQ (X i) (time.rest (r i)) (P i))
    (fun i => by
      rw [turn_as _ _ (1-(t i).val),off_center (k i)]
      exact u ((body (X i)).hinge (idxC (X i))) _) (fun i => by
      rw [turn_as _ _ 1]
      have s := off_center (x:=X i) (k i) time.start (P i)
      unfold sampleStep at s
      erw [time.initial,show time.start.val = 0 from rfl,sub_zero] at s
      rw [s]
      exact u ((body (X i)).hinge (idxC (X i))) _) rfl
  have e := tendsto_nhds_unique r₁.right y.left
  rw [e] at r₁
  exact r₁.trans y

end Trend
end
end Bloom.Plan.MeshCert.Accuracy
