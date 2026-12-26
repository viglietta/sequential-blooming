import Blooming.CornerApproachSetting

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

namespace Transit

def slice (w : Bool) : List (Fin 30) :=
  if w then [4,6,22,28,29] else [14,26,27,28,29]

def InSlice (w : Bool) : Token → Prop
  | .inl k => k ∈ slice w
  | .inr _ => True

def Part (w : Bool) (f : Pattern.Face n) :=
  kind f = some .Q ∧ (f = Pattern.W ↔ w = true)

variable {w : Bool}

theorem record_core {j : Flag} {k : Fin 30} (a : k.val < 28)
    (u : some j ∈ Realize.record 1 k.val) (e : j = .Q ∨ j = .guard) :
    k ∈ slice (decide (j = .guard)) := by
  rcases e with rfl|rfl
  · exact (show ∀ r : Fin 30, r.val < 28 → some Flag.Q ∈ Realize.record 1 r.val →
      r ∈ slice false from by decide +kernel) k a u
  exact (show ∀ r : Fin 30, r.val < 28 → some Flag.guard ∈ Realize.record 1 r.val →
      r ∈ slice true from by decide +kernel) k a u

theorem slice_core {f : Pattern.Face n} (p : Part w f) (k : Fin 30)
    (e : f ∈ corners (core n k)) : k ∈ slice w := by
  by_cases h : 28 ≤ k.val
  · have b : k = 28 ∨ k = 29 := by omega
    rcases b with rfl|rfl <;> cases w <;> decide
  have z : core n k = core n ⟨k.val%30,Nat.mod_lt _ (by decide)⟩ :=
    congrArg (core n) (Fin.ext (Nat.mod_eq_of_lt k.isLt).symm)
  rw [z,Realize.lift_record n _ (by omega)] at e
  obtain ⟨g,b,rfl⟩ := List.mem_map.mp e
  obtain ⟨q,s⟩ := p
  rcases g with _|j
  · cases q
  have d : j = .guard ↔ w = true := by simpa [Pattern.W,Pattern.label] using s
  have u : j = .Q ∨ j = .guard := by
    simp only [Option.map,kind] at q
    split at q
    next t => exact .inr t
    exact .inl (Option.some.inj q)
  have v : decide (j = .guard) = w := by simp [d]
  rw [← v]
  exact record_core (by omega) b u

theorem from_slice {f : Pattern.Face (N x)} (q : Part w f)
    {p : V} (h : (body x).onFace (number f) p)
    {L : V → ℝ} (lin : Linear L) (test : ∀ k, InSlice w k → 0 < L (sample x k)) :
    0 < L p := by
  apply (x.valid.signs.from_corners h lin (strict:=true) ?_).2 rfl
  intro b m e
  have initial (k : Fin 30) (u : b = core (N x) k) :
      0 < L (x.valid.table.atPoint b) := by
    subst b
    have h := test (.inl k) (slice_core q k e)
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
    apply (test (.inr g) trivial).trans_le
    rw [v,v]
    exact add_le_add_left q c

def samples (w : Bool) := (slice w).map Sum.inl ++ Code.gridList.map Sum.inr

theorem simple (v : PhysicalTest.Point) {k : Token} (h : InSlice w k) :
    ∃ a ∈ samples w, target v a = target v k := by
  rcases k with k|⟨b,d,r⟩
  · exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨k,h,rfl⟩),rfl⟩
  exact ⟨.inr ⟨b,d,false⟩,List.mem_append_right _ (by cases b <;> cases d <;> decide),rfl⟩

end Transit
end Finish
end
end Bloom.Plan.MeshCert
