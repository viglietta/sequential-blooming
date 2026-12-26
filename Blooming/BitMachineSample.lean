import Blooming.BitMachineData
import Blooming.BitMachineEvery

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)
open Radical.Uniform (Scalar Dictionary)
variable {A B C X Y : Type} {w : X → Word} {v : Y → Word} {l : X → List ℚ}
open Polynomial
noncomputable section

theorem choices {F : Finset A} {r : A → B → Prop} (h : ∀ z ∈ F, ∃ i, r z i) :
    ∃ l : List B, l.length ≤ F.card ∧ ∀ z ∈ F, ∃ i ∈ l, r z i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert a F fresh ih =>
    obtain ⟨i,ok⟩ := h a (by simp)
    obtain ⟨l,le,cover⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    refine ⟨i::l,by simpa [Finset.card_insert_of_notMem fresh] using le,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|m
    · exact ⟨i,List.mem_cons_self,ok⟩
    obtain ⟨j,mj,e⟩ := cover _ m
    exact ⟨j,List.mem_cons_of_mem _ mj,e⟩

def witness (p : Polynomial ℝ) (us : List Test) :=
  ∃ z ∈ p.roots.toFinset, z ∈ Set.Icc (0:ℝ) 1 ∧ ∀ u ∈ us, (Formula.encode u).run z

theorem short (p : Polynomial ℝ) (us : List Test) (h : p.natDegree ≤ 63) :
    witness p us ↔ ∀ l : List (Fin us.length), l.length ≤ 63 → witness p (l.map us.get) := by
  classical
  constructor
  · rintro ⟨z,hz,t,u⟩ l _
    exact ⟨z,hz,t,fun x hx => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact u _ (List.get_mem ..)⟩
  intro yes
  by_contra no
  let F := p.roots.toFinset.filter (fun z => z ∈ Set.Icc (0:ℝ) 1)
  have bad (z : ℝ) (hz : z ∈ F) :
      ∃ i : Fin us.length, ¬ (Formula.encode (us.get i)).run z := by
    by_contra! ok
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hz
    apply no
    refine ⟨z,m,e,fun u hu => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    exact ok i
  obtain ⟨l,le,cover⟩ := choices bad
  have cap : F.card ≤ 63 :=
    (Finset.card_filter_le ..).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans h))
  obtain ⟨z,hz,t,u⟩ := yes l (le.trans cap)
  obtain ⟨i,m,e⟩ := cover z (Finset.mem_filter.mpr ⟨hz,t⟩)
  exact e (u _ (List.mem_map_of_mem m))

end
end Bloom.Search.Binary.Turn
