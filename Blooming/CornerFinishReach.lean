import Blooming.CornerFinishLanding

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
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace PostT

abbrev head (x : Sample) := x.specimen.index .T
abbrev first (x : Sample) := x.specimen.index .Q
abbrev nextV (x : Sample) := x.specimen.index .V
def fanbase (x : Sample) (y : V) := (body x).lift (nextV x) ((body x).lift (first x) y)
def nearTip (k : Token) := k ∈ foot ∨ ∃ g, k = .inr g

theorem lower {p : V} (h : (body x).onFace (first x).succ p)
    {L : V → ℝ} (lin : Linear L) (test : ∀ k, nearTip k → 0 < L (sample x k)) :
    0 < L p := by
  have h₀ : (body x).onFace (number (Pattern.label .Q)) p := h
  apply (x.valid.signs.from_corners h₀ lin (strict:=true) ?_).2 rfl
  intro b m e
  have initial (k : Fin 30) (u : b = core (N x) k) :
      0 < L (x.valid.table.atPoint b) := by
    subst b
    have h := test (.inl k) (.inl (foot_bound k e))
    change 0 < L (x.valid.table.atPoint (core (N x) ⟨k.val%30,_⟩)) at h
    simp only [Nat.mod_eq_of_lt k.isLt] at h
    exact h
  suffices 0 < L (x.valid.table.atPoint b) from ⟨this.le,fun _ => this⟩
  rcases divide m with ⟨j,t⟩|⟨j,t⟩
  · exact initial ⟨j.val,by omega⟩ t
  cases j with
  | cap => exact initial 29 t
  | strip i a =>
    subst b
    obtain ⟨u,c,v⟩ := lin
    obtain ⟨g,q⟩ := grid x i a u
    apply (test (.inr g) (.inr ⟨_,rfl⟩)).trans_le
    rw [v,v]
    exact add_le_add_left q c

theorem base_distance (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ p, (body (X i)).onFace (first (X i)).succ p →
      dot (arm v) (fanbase (X i) p) < 860 := by
  have entry (k : Token) :
      ∀ᶠ i in ℱ, nearTip k →
        dot (arm v) (fanbase (X i) (sample (X i) k)) < 860 := by
    by_cases e : nearTip k
    · let one : Flag → ℝ := fun _ => 1
      have b := (full h box).step one (j:=.Q) (.inr rfl) (sample_limit h box k)
      have a := (full h box).step one (j:=.V) (.inl rfl) b
      have z := tend_dot (tendsto_const_nhds (x:=arm v)) a
      rw [axis_component,axis_component] at z
      exact (z.eventually (gt_mem_nhds (short box e))).mono (fun _ t _ => t)
    exact Eventually.of_forall (fun _ i => (e i).elim)
  filter_upwards [eventually_all.mpr entry] with i e p hp
  let d := body (X i)
  let f := fanbase (X i)
  have r : Linear (fun y => dot (arm v) (f y)) :=
    affine_path d (fun _ => time.finish) [nextV (X i),first (X i)] _
  have c : Linear (fun _ => (860:ℝ)) := ⟨0,860,by intro;simp [dot]⟩
  exact sub_pos.mp (lower hp (c.minus r) (fun k u => sub_pos.mpr (e k u)))

attribute [local irreducible] reference target
set_option maxHeartbeats 420000
theorem cap_distance (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ p, (body (X i)).onFace (head (X i)).succ p →
      860 < dot (arm v) ((body (X i)).lift (head (X i)) p) := by
  have entry (k : Token) :
      ∀ᶠ i in ℱ, k ∈ top →
        860 < dot (arm v) ((body (X i)).lift (head (X i)) (sample (X i) k)) := by
    by_cases e : k ∈ top
    · have a := step h box (fun _ => 1) (j:=.T) (by decide) (sample_limit h box k)
      have b := land box e
      unfold atEnd at b
      have z := tend_dot (tendsto_const_nhds (x:=arm v)) a
      exact (z.eventually (lt_mem_nhds b)).mono (fun _ t _ => t)
    exact Eventually.of_forall (fun _ i => (e i).elim)
  filter_upwards [eventually_all.mpr entry] with i e p hp
  have b : (body (X i)).onFace (number (Pattern.label .T)) p := hp
  obtain ⟨k,u,g⟩ := least b (L:=fun y => dot (arm v) ((body (X i)).lift (head (X i)) y))
    (affine_path (body (X i)) (fun _ => time.finish) [head (X i)] _)
  exact (e k (top_bound u)).trans_le g

end PostT
end Finish
end
end Bloom.Plan.MeshCert
