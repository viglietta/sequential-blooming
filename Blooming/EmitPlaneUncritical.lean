import Blooming.EmitPlaneEscape
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Release
open Swivel (pole)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (A)
open Compact.Emit (register)
open Scale (eps nu)

open Realize.Skyline (TestPath)
open Realize (members tend_dot)
open Cert.Ref (Pt O)
open Contact (remains edgeScore)
open Pattern (W number)
open Spatial.Panel.Strip

def passed :=
  let ok := fun p => Cert.Expr.positive bounds (-Contact.reading 0 (path.send p)-2)
  [6,22,28,29].all (fun i => ok (Realize.corner i)) &&
  [788,831].all fun r => [0,8].all fun d => [-(9/4096),0].all fun h =>
    ok (O + MeshCert.mark r d h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem verified : passed = true := by decide +kernel

def Reserve (x : Sample) (s : Fin (dim x) → Time) :=
  (∀ k ∈ [6,22,28,29], edgeScore truth 0 (viewed x s k) ≤ -1) ∧
  ∀ r ∈ [788,831], ∀ d ∈ [0,8], ∀ t ∈ [-(9/4096),0],
    edgeScore truth 0 (viewW x s (lift x.axes ⟨r,d,t⟩)) ≤ -1

variable (t : α → Time)
variable (g : Trend ℱ c X truth) {s : ∀ i, Fin (dim (X i)) → Time}
variable (w : ∀ i, Working (X i) (s i))
include g
include w in
theorem reserve : ∀ᶠ i in ℱ, Reserve (X i) (run (X i) (s i) (t i)) := by
  have p := verified
  simp only [passed,List.all_eq_true,Bool.and_eq_true] at p
  apply Filter.Eventually.and
  · apply members [6,22,28,29]
    intro k mk
    apply ceiling t g w (p:=Realize.corner k) _ (p.1 k mk)
    have f := g.past.flight g.box
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mk
    rcases mk with rfl|rfl|rfl|rfl
    · exact f.fixed.corners 6 (by decide)
    · exact f.fixed.corners 22 (by decide)
    · exact f.endpoints 28 (by decide)
    exact f.endpoints 29 (by decide)
  apply members [788,831]
  intro r hr
  apply members [0,8]
  intro d hd
  apply members [-(9/4096),0]
  intro h₁ hh
  have r0 : ∃ t ∈ ([788,831] : List Cert.Ref.X), eval truth t = r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨788,by simp,show ((788:Int):ℝ) = _ by norm_num⟩
    · exact ⟨831,by simp,show ((831:Int):ℝ) = _ by norm_num⟩
  have d0 : ∃ t ∈ ([0,8] : List Cert.Ref.X), eval truth t = d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact ⟨0,by simp,show ((0:Int):ℝ) = _ by norm_num⟩
    · exact ⟨8,by simp,show ((8:Int):ℝ) = _ by norm_num⟩
  have h0 : ∃ t ∈ ([-(9/4096),0] : List Cert.Ref.X), eval truth t = h₁ := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl
    · exact ⟨-(9/4096),by simp,show -(((9:Int):ℝ)/((4096:Int):ℝ)) = _ by norm_num⟩
    · exact ⟨0,by simp,show ((0:Int):ℝ) = _ by norm_num⟩
  obtain ⟨x,mx,rfl⟩ := r0
  obtain ⟨y,my,rfl⟩ := d0
  obtain ⟨z,mz,rfl⟩ := h0
  apply ceiling t g w (p:=O + MeshCert.mark x y z) _ (p.2 x mx y my z mz)
  have q : Cert.Ref.Panel.delta truth (O + MeshCert.mark x y z) = atMark truth (eval truth x) (eval truth y) (eval truth z) := by
    rw [Cert.Ref.Panel.delta,Cert.Ref.Panel.add_pt,add_sub_cancel_left]
    rfl
  rw [q]
  exact g.past.align.limit g.box tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

set_option maxHeartbeats 1800000
omit g in
theorem elevated {x : Sample} {s : Fin (dim x) → Time} (a : Reserve x s)
    (p : Local.shade x truth s 4 < 0) : Contact.highOK x s truth 0 := by
  intro y z e
  rcases panel_corners z (.inl rfl) e with ⟨j,hj,rfl⟩|⟨k,hk⟩
  · apply Contact.lamps (fun i => edgeScore truth 0 (viewed x s i) < 0) _ _ _ j hj
    · rw [Contact.edgeScore,zero_mul,add_zero]
      exact p
    · exact (a.1 22 (by decide)).trans_lt (by norm_num)
    intro k b
    have m : k ∈ [6,22,28,29] := (by decide : ∀ i ∈ [6,28,29], i ∈ [6,22,28,29]) k b
    exact (a.1 k m).trans_lt (by norm_num)
  obtain ⟨v,b,h⟩ := Contact.along_score truth 0
  apply lt_of_le_of_lt _ (by norm_num : (-1:ℝ)<0)
  rw [h,←le_sub_iff_add_le]
  apply over_rows x s _ _ _ _ hk
  intro r hr d hd u hu
  rw [le_sub_iff_add_le,←h]
  exact a.2 r hr d hd u hu
end Release
end
end Bloom.Plan.MeshCert.Accuracy
