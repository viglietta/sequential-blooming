import Blooming.EmitPlaneVerticalImages

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Finish (body)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Wall
open Cert.Ref (Pt O)
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (rim)
open Pattern (W number)
open Finish (Quad Piece coefficient)
open Finish.Transit (Fixed ClockAt)
open Finish.Transit.GateV (state)
open Realize (Data)
open Trace (Flag)
open Contact (signedA lowOK headA)
variable {x : Sample} {p : ClockAt x}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

open Finish (gear steps trace pulseAt model)
open Finish.Code (action timeCode zero E)
open Cert.Ref.Panel (sub_pt)

def Safe (x : Sample) :=
  ∀ p, Finish.Transit.Fixed x state p → signedA x p 22 < 0 → signedA x p 23 < 0 →
    ∀ t : Time, lowOK x (put p (x.specimen.index .V) t)

theorem first_positive (m : Finish.Transit.Fixed x state p) (k : ℕ) (h : signedA x p k < 0) :
    0 < coefficient 0 (fun r => reading x p k r) := by
  have e : position x p time.start = p := by
    funext j
    by_cases a : j = x.specimen.index .V
    · subst j
      have b : position x p time.start (x.specimen.index .V) = time.start :=
        ite_eq_left (show x.specimen.index .V = x.specimen.index .V from rfl)
      exact b.trans (show p (x.specimen.index .V) = time.start from m .V).symm
    exact ite_eq_right a
  change 0 < reading x p k 0
  rw [exact_reading m,value,show all.atTime 0 = time.start from rfl,e]
  exact mul_pos (denom_pos ..) (neg_pos.mpr h)

attribute [local irreducible] reading value Contact.signedA measure Finish.coefficient

theorem checks (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (s : ∀ i, ClockAt (X i)) (k : ℕ) (m : k ∈ rim (some .a)) (r : Fin 3) :
    ∀ᶠ i in ℱ, Finish.Transit.Fixed (X i) state (s i) → signedA (X i) (s i) 22 < 0 →
      signedA (X i) (s i) 23 < 0 → 0 < coefficient r (fun j => reading (X i) (s i) k j) := by
  by_cases e : r = 0 ∧ (k = 22 ∨ k = 23)
  · obtain ⟨rfl,b⟩ := e
    filter_upwards with i u a d
    rcases b with rfl|rfl
    · exact first_positive (x:=X i) (p:=s i) u 22 a
    exact first_positive (x:=X i) (p:=s i) u 23 d
  have u : k < 30 := (by decide : ∀ n ∈ rim (some .a), n < 30) k m
  have a := reading_limit h box s ⟨k,u⟩
  have q : Tendsto (fun i => coefficient r (fun j => reading (X i) (s i) k j))
      ℱ (𝓝 (coefficient r (fun j => eval v (measure k j)))) := by
    by_cases p : r = 1
    · simp only [coefficient,p,ite_true]
      exact (((a 1).const_mul 4).sub (a 0)).sub (a 2)
    simp only [coefficient,ite_eq_right p]
    exact a r
  exact (q.eventually (lt_mem_nhds (reference_positive box m r e))).mono fun _ t _ _ _ => t

theorem release (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Safe (X i) := by
  unfold Safe
  apply Contact.throughout (fun _ _ => time.start)
  intro s
  have w : ∀ᶠ i in ℱ, ∀ k ∈ rim (some .a), ∀ r : Fin 3,
      Finish.Transit.Fixed (X i) state (s i) → signedA (X i) (s i) 22 < 0 →
      signedA (X i) (s i) 23 < 0 → 0 < coefficient r (fun j => reading (X i) (s i) k j) :=
    Realize.members _ _ (fun k m => eventually_all.mpr (checks h box s k m))
  filter_upwards [w] with i b m a d t k e
  have y : ∀ r : Fin 3, 0 < coefficient r (fun j => value (X i) (s i) k (all.atTime j)) := by
    intro r
    simp only [←exact_reading m]
    exact b k e r m a d
  have z := (quadratic (X i) (s i) k).positive all y t t.property
  rw [value] at z
  exact neg_pos.mp (pos_of_mul_pos_right z (denom_pos ..).le)

theorem low (g : Trend ℱ c X truth) : ∀ᶠ i in ℱ, Safe (X i) := release g.past g.box
end Wall
end
end Bloom.Plan.MeshCert.Accuracy
