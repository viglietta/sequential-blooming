import Blooming.MeshCertLabels

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Mesh.Frame (Plane)

def Band (x : Point) := 788 ≤ x.r ∧ x.r ≤ 831 ∧ 0 ≤ x.d ∧ x.d ≤ 8 ∧
  -(9/4096) ≤ x.h ∧ x.h ≤ 0

variable (s : f.Small a κ)
include s

theorem cap_unique : f.Unique n 830 (f.foot a) := by
  refine f.unique_of_cell (by norm_num) (by norm_num) le_rfl ?_ (fun i l => False.elim (i.isLt.not_ge l))
  intro i _
  have b := f.center_band (r:=830) (by norm_num) (by norm_num) i
  linarith only [b.1,s.near.2,s.budget,s.one]

theorem place_ok (x : New n) (u : Plane n) :
    0 ≤ f.slack a κ (x.place f a κ) u ∧
      (f.slack a κ (x.place f a κ) u = 0 ↔ name u ∈ corners x.triple) := by
  rw [x.labels]
  cases x with
  | strip i side => exact s.vertex i side u
  | cap =>
    cases u with
    | side =>
      have e : f.foot a + a * f.height n 830 (f.foot a) = 0 := s.foot_test.zero
      exact ⟨e.ge,iff_true_intro e⟩
    | endPlane => simp [Frame.slack,New.place,Frame.guard,New.incident]
    | data j =>
      simp only [New.place,Frame.slack,New.incident]
      by_cases e : j.val = n
      · simp [e]
      · have h := sub_pos.mpr (cap_unique s j.val (Nat.le_of_lt_succ j.isLt) e)
        exact ⟨h.le,iff_of_false h.ne' e⟩

theorem band (x : New n) : Band (x.place f a κ) := by
  cases x with
  | strip i side =>
    let r := if side then f.left a i else f.right κ i
    have t : 788 ≤ r ∧ r ≤ 831 := by
      obtain ⟨l,u,g,h⟩ := s.bounds i
      unfold r
      split <;> constructor <;> linarith only [l,u,g,h]
    have z : r ≤ 832 := by linarith only [t.2]
    obtain ⟨p,q⟩ := f.ridge_bound t.1 z i
    have c : 0 ≤ f.D r i + a*f.ridge i r := (s.vertex i side .side).1
    have g : 0 ≤ f.D r i := by linarith only [c,mul_nonpos_of_nonneg_of_nonpos s.side.le q]
    have w : -(9/4096) ≤ f.ridge i r := by linarith only [p,s.budget,s.one]
    exact ⟨t.1,t.2,g,(f.size t.1 z i).2.le,w,q⟩
  | cap =>
    obtain ⟨l,u⟩ := s.near
    have b : f.foot a ≤ 8 := by linarith only [u,s.budget,s.one]
    have m := (abs_le.mp (f.bound (r:=830) (by norm_num) (by norm_num) le_rfl
      (show -1 ≤ f.foot a by linarith only [l]) b)).1
    have k : f.foot a + a * f.height n 830 (f.foot a) = 0 := s.foot_test.zero
    have h : f.height n 830 (f.foot a) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith only [k,l]) s.side
    have w : -(9/4096) ≤ f.height n 830 (f.foot a) := by linarith only [m,s.one,s.budget]
    exact ⟨by norm_num [New.place],by norm_num [New.place],l,b,w,h⟩

end
end Bloom.Plan.MeshCert
