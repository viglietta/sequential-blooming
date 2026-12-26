import Blooming.PanelEdgeCert

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
open Cert.Ref
open Compact.Emit (register)

namespace Contact
variable {x : Sample} {s : Fin (x.specimen.n+16) → Time}
open Realize.Skyline (TestPath)
open Cert.Ref.Panel (delta eval)

def reserve (x : Sample) (v : PhysicalTest.Point) (c : ℝ) :=
  (∀ k ∈ [6,28,29], Below x c v (x.specimen.node k)) ∧
  ∀ r ∈ [788,831], ∀ d ∈ [0,8], ∀ t ∈ [-(9/4096),0], Below x c v (lift x.axes ⟨r,d,t⟩)

theorem fence (a : TestPath false) (g : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {c : Cert.Ref.X} (m : c ∈ [47/10,48/10]) :
    ∀ᶠ i in ℱ, reserve (X i) v (eval v c) := by
  have t : certify a.send = true := by rw [a.rule];exact send_score
  simp only [certify,List.all_eq_true,Bool.and_eq_true] at t
  have p := t c m
  apply Filter.Eventually.and
  · apply members [6,28,29]
    intro k mk
    apply lower_edge (p:=Realize.corner k) a g box _ (p.1 k mk)
    have f := g.flight box
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mk
    rcases mk with rfl|rfl|rfl
    · exact f.fixed.corners 6 (by decide)
    · exact f.endpoints 28 (by decide)
    exact f.endpoints 29 (by decide)
  apply members [788,831]
  intro r hr
  apply members [0,8]
  intro d hd
  apply members [-(9/4096),0]
  intro h₁ hh
  have r0 : ∃ t ∈ ([788,831] : List Cert.Ref.X), eval v t = r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨788,by simp,show ((788:Int):ℝ) = _ by norm_num⟩
    · exact ⟨831,by simp,show ((831:Int):ℝ) = _ by norm_num⟩
  have d0 : ∃ t ∈ ([0,8] : List Cert.Ref.X), eval v t = d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact ⟨0,by simp,show ((0:Int):ℝ) = _ by norm_num⟩
    · exact ⟨8,by simp,show ((8:Int):ℝ) = _ by norm_num⟩
  have h0 : ∃ t ∈ ([-(9/4096),0] : List Cert.Ref.X), eval v t = h₁ := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl
    · exact ⟨-(9/4096),by simp,show -(((9:Int):ℝ)/((4096:Int):ℝ)) = _ by norm_num⟩
    · exact ⟨0,by simp,show ((0:Int):ℝ) = _ by norm_num⟩
  obtain ⟨x,mx,rfl⟩ := r0
  obtain ⟨y,my,rfl⟩ := d0
  obtain ⟨z,mz,rfl⟩ := h0
  apply lower_edge (p:=O + mark x y z) a g box _ (p.2 x mx y my z mz)
  have q : delta v (O + mark x y z) = atMark v (eval v x) (eval v y) (eval v z) := by
    rw [Panel.delta,Panel.add_pt,add_sub_cancel_left]
    rfl
  rw [q]
  exact g.align.limit box tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

theorem reserve_row {p : Triple x.specimen.n} {i} {c : ℝ}
    (b : reserve x v c) (m : p = rowC i ∨ p = rowW i) :
    Below x c v (x.specimen.table.atPoint p) := by
  intro s h
  obtain ⟨w,t,q⟩ := along_score v c
  rw [q,←le_sub_iff_add_le]
  apply over_rows x s _ _ _ _ m
  intro r hr d hd k hk
  rw [le_sub_iff_add_le,←q]
  exact b.2 r hr d hd k hk s h

def FreeHigh (x : Sample) := ∀ (v : PhysicalTest.Point) s,
    Realize.Shows x.specimen (Realize.Skyline.z false) s →
    ∀ c : ℝ, 47/10 ≤ c → c ≤ 48/10 →
    edgeScore v c (stopFoot x s 4) < 0 → edgeScore v c (stopFoot x s 22) < 0 →
    highOK x s v c

theorem within {u v : PhysicalTest.Point} {c : ℝ} {p : V}
    (a : 47/10 ≤ c) (b : c ≤ 48/10) (l : edgeScore u (47/10) p ≤ -1)
    (r : edgeScore u (48/10) p ≤ -1) : edgeScore v c p < 0 := by
  rw [coefficients v u]
  unfold edgeScore at *
  rcases le_total (PanelB.q u p) 0 with e|e
  · linarith only [l,mul_le_mul_of_nonpos_right a e]
  linarith only [r,mul_le_mul_of_nonneg_right b e]

theorem lamps (P : Nat → Prop) (a : P 4) (b : P 22) (p : ∀ i ∈ [6,28,29], P i) :
    ∀ j ∈ light, P j := by
  intro j e
  simp only [light,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact p _ (by decide)
  · exact b
  · exact p _ (by decide)
  exact p _ (by decide)

set_option maxHeartbeats 1800000 in
theorem combine (l : reserve x v (47/10)) (r : reserve x v (48/10)) : FreeHigh x := by
  intro u s h c m n p q y z e
  rcases panel_corners z (.inl rfl) e with ⟨j,hj,rfl⟩|⟨k,hk⟩
  · apply lamps (fun i => edgeScore u c (stopFoot x s i) < 0) p q _ j hj
    intro i t
    exact within m n (l.1 i t s h) (r.1 i t s h)
  exact within m n (reserve_row l hk s h) (reserve_row r hk s h)

theorem high_enough (g : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, FreeHigh (X i) := by
  let a : TestPath false := ⟨Realize.Skyline.step false,rfl⟩
  have k := fence a g box (c:=47/10) (by simp)
  have t := fence a g box (c:=48/10) (by simp)
  rw [show eval v (47/10) = 47/10 by change ((47:ℤ):ℝ)/((10:ℤ):ℝ) = _;norm_num] at k
  rw [show eval v (48/10) = 48/10 by change ((48:ℤ):ℝ)/((10:ℤ):ℝ) = _;norm_num] at t
  filter_upwards [k,t] with i l r
  exact combine l r

end Contact

end
end Bloom.Plan.MeshCert
