import Blooming.PanelFlight
import Blooming.PanelBand

namespace Bloom.Realize.Skyline
noncomputable section
open Spatial Spatial.Panel.Strip
open Trace (Flag)
open Cert.Ref
open Cert.Ref.Panel (eval delta pt relative)
open Filter Topology
open PhysicalTest (Point)
open Plan.MeshCert (mark atMark)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}
open Plan.MeshCert (Align Sample)
variable {X : α → Sample}
set_option maxHeartbeats 350000

variable {mode : Bool}

def Apart (mode : Bool) (j : Option Flag) (D : Data) (x : Spatial.V) :=
    ∀ s, Shows D (z mode) s → ∀ f, member f →
      dot (-(choose mode j).dir) (Spatial.Panel.place D.body s f x) ≤
        -((↑(choose mode j).cut:ℝ) + 1)

theorem points (a : TestPath mode) (h : Fan ℱ F v) (box : Cert.Brackets bounds v)
    {j : Option Flag} (g : j ∈ beyond) :
    ∀ᶠ i in ℱ, ∀ k ∈ lit mode j, Apart mode j (F i) ((F i).node k) := by
  apply members (lit mode j)
  intro k m
  have r : Tendsto (fun i => (F i).node k) ℱ (𝓝 (delta v (corner k))) := by
    have p : k ∈ light := by
      unfold lit at m
      split at m
      · simp at m;subst k;decide
      exact m
    clear m
    simp only [light,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl|rfl|rfl
    · exact h.fixed.corners 4 (by decide)
    · exact h.fixed.corners 6 (by decide)
    · exact h.fixed.corners 22 (by decide)
    · exact h.endpoints 28 (by decide)
    · exact h.endpoints 29 (by decide)
  exact barrier a (p:=corner k) h box r (clears a g box m)

theorem edges (a : TestPath mode) (h : Fan ℱ (fun i => (X i).specimen) v)
    (b : Plan.MeshCert.Align ℱ (fun i => (X i).axes) v) (box : Cert.Brackets bounds v)
    {j : Option Flag} (g : j ∈ beyond) :
    ∀ᶠ i in ℱ, ∀ r ∈ [788,831], ∀ d ∈ [0,8], ∀ t ∈ [-(9/4096),0],
      Apart mode j (X i).specimen (Plan.MeshCert.lift (X i).axes ⟨r,d,t⟩) := by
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
  have p := a.checked g
  simp only [TestPath.good,Bool.and_eq_true,List.all_eq_true] at p
  have u : gauge v (choose mode j) (a.send (O + mark x y z)) :=
    above box (p.2 x mx y my z mz)
  apply barrier a h box _ u
  have q : delta v (O + mark x y z) = atMark v (eval v x) (eval v y) (eval v z) := by
    rw [Panel.delta,Panel.add_pt,add_sub_cancel_left]
    rfl
  rw [q]
  exact b.limit box tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

end
end Bloom.Realize.Skyline
