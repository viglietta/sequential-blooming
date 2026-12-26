import Blooming.BitMachineVia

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

abbrev Key := Bool × Option (Fin 14)

def atKey (u : Test) (k : Key) : Polynomial ℝ :=
  let p := match k.2 with
    | none => u.value.poly
    | some j => (condAt u j).2.poly
  if k.1 then -p else p

def Cand (us : List Test) (p : Polynomial ℝ) :=
  p = Polynomial.X ∨ p = Polynomial.X - 1 ∨ p = 1 ∨
  ∃ i : Fin us.length, ∃ k, p = atKey (us.get i) k

variable {p q : Polynomial ℝ}

theorem from_pos (m : p ∈ (Formula.pos q).factors) : p = q := by
  by_cases e : q = 0 <;> simp [Formula.factors,e] at m
  exact m

theorem from_all (vs : List Formula) (m : p ∈ (Formula.all vs).factors) (h : p ≠ 1) :
    ∃ u ∈ vs, p ∈ u.factors := by
  induction vs with
  | nil => exact (h (from_pos m)).elim
  | cons u vs ih =>
    rw [Formula.all,Formula.factors,List.mem_append] at m
    rcases m with m|m
    · exact ⟨u,List.mem_cons_self,m⟩
    obtain ⟨v,hv,e⟩ := ih m
    exact ⟨v,List.mem_cons_of_mem _ hv,e⟩

theorem from_check (c : Check) (m : p ∈ (Formula.check c q).factors) :
    p = q ∨ p = -q := by
  cases c
  · rw [Formula.check,Formula.factors,List.mem_append] at m
    exact m.imp (fun x => from_pos x) (fun x => from_pos x)
  · exact .inl (from_pos m)
  exact .inr (from_pos m)

theorem from_row (u : Test) (m : p ∈ (Formula.encode u).factors) (h : p ≠ 1)
    (size : u.gate.length ≤ 14) : ∃ k, p = atKey u k := by
  rw [Formula.encode,Formula.factors,Formula.factors,List.mem_append] at m
  rcases m with m|m
  · obtain ⟨v,r,t⟩ := from_all _ m h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp r
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    let j : Fin 14 := ⟨i.val,i.isLt.trans_le size⟩
    have e : condAt u j = u.gate.get i := by
      simp [condAt,j]
    rcases from_check _ t with t|t
    · exact ⟨(false,some j),by simpa [atKey,e] using t⟩
    exact ⟨(true,some j),by simpa [atKey,e] using t⟩
  rw [Formula.factors,Formula.body] at m
  split at m
  · exact ⟨(false,none),from_pos m⟩
  exact ⟨(true,none),from_pos m⟩

theorem from_list {us : List Test} (size : ∀ i, (us.get i).gate.length ≤ 14)
    (m : p ∈ (Formula.combine us).list) : Cand us p := by
  rw [Formula.list,List.mem_cons,List.mem_cons] at m
  rcases m with e|e|m
  · exact .inl e
  · exact .inr (.inl e)
  by_cases h : p = 1
  · exact .inr (.inr (.inl h))
  obtain ⟨v,r,t⟩ := from_all _ m h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp r
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
  exact .inr (.inr (.inr ⟨i,from_row _ t h (size i)⟩))

theorem menu (us : List Test) (size : ∀ i, (us.get i).gate.length ≤ 14) :
    (Sentence.combine us).succeeds = true ↔
    ∃ p, Cand us p ∧ ∃ q, Cand us q ∧ witness (rootProbe p q) us := by
  rw [(Sentence.combine_rep us).succeeds]
  constructor
  · intro ok
    simp only [Formula.succeeds,List.any_eq_true,decide_eq_true_eq,Formula.count_pos,
      Formula.clocked_ok] at ok
    obtain ⟨p,hp,q,hq,z,hz,mem,good⟩ := ok
    exact ⟨p,from_list size hp,q,from_list size hq,z,hz,mem,by
      simpa only [Formula.combine,Formula.all_ok,List.forall_mem_map] using good⟩
  rintro ⟨_,_,_,_,z,_,mem,good⟩
  rw [Formula.succeeds_iff]
  exact ⟨⟨z,mem⟩,by simpa only [Formula.combine,Formula.all_ok,List.forall_mem_map] using good⟩

end
end Bloom.Search.Binary.Turn
