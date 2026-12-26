import Blooming.PanelScope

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

def short (i : Nat) := Cert.Expr.positive bounds
    (10000 - Cert.V.dot (node i - O) (node i - O))

theorem clips : short 2 = true ∧ short 17 = true := by decide +kernel

theorem little (box : Cert.Brackets bounds v) {i : Nat} (m : short i = true) :
    mag (relative v i) < 100 := by
  have q := Cert.Expr.pos Cert.realRoot box m
  change 0 < ((10000:ℤ):ℝ) - Spatial.sq (relative v i) at q
  rw [Int.cast_ofNat,←mag_sq] at q
  nlinarith only [q]

def Close (D : Data) := ∀ i ∈ [2,5,14,15,16,17,24,25,27], mag (D.node i) ≤ 100

theorem short_list (box : Cert.Brackets bounds v) (h : Fan ℱ F v)
    : ∀ᶠ i in ℱ, SixSmall (F i).table → Close (F i) := by
  have b {k j : Nat} (l : Tendsto (fun i => (F i).node k) ℱ (𝓝 (relative v j)))
      (m : short j = true) : ∀ᶠ i in ℱ, mag ((F i).node k) ≤ 100 :=
    (tend_dot l l).sqrt.eventually (ge_mem_nhds (little box m))
  filter_upwards [b (h.fixed.corners 2 (by decide)) clips.1,
    b (h.fixed.corners 17 (by decide)) clips.2,b h.fixed.split clips.2] with i a c d u j m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact u 5 (by decide)
  · exact u 14 (by decide)
  · exact u 15 (by decide)
  · exact u 16 (by decide)
  · exact c
  · exact d
  · exact u 25 (by decide)
  · exact u 27 (by decide)

theorem Close.tiny {mode : Bool} {D : Data} (h : Close D) {j : Option Flag} (g : j ∈ nearList)
    {k : Nat} (m : k ∈ rim j) :
    mag (D.follow (z mode) (pathOut j) (D.node k)) ≤ 300 := by
  have t : ∀ q ∈ nearList, ∀ i ∈ rim q, i ∈ [2,5,14,15,16,17,24,25,27] := by decide +kernel
  have a := h k (t j g k m)
  have u (x : Spatial.V) : D.actual (z mode) .P x = x := by cases mode <;> exact Hinge.initial ..
  simp only [nearList,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl
  · change mag (D.actual (z mode) .P _) ≤ _
    rw [u]
    exact a.trans (by norm_num)
  · have w := D.body.fixes (D.index .Z) (D.node 5)
      (support D (k:=5) (f:=some .Z) (by decide)).2
      (by rw [D.table.fixed,Data.index,Pattern.tree_parent]; exact (support D (k:=5) (f:=none) (by decide)).2)
      (z mode .Z)
    exact (mag_moved _ _ (D.node k) _ w).trans (by linarith only [a,h 5 (by decide)])
  change mag (D.actual (z mode) .P (D.actual (z mode) .R _)) ≤ _
  rw [u]
  have w := fixed D .R (by decide) (z mode .R)
  exact (mag_moved _ _ _ _ w).trans (by
    change mag (D.node k) + 2 * mag (D.node 24) ≤ _
    linarith only [a,h 24 (by decide)])

end
end Bloom.Realize.Skyline
