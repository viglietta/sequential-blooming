import Blooming.CornerCert

namespace Bloom.Plan.Table
open Spatial Spatial.Corner Target Pattern
noncomputable section
variable {n : Nat} {d : Solid (n+16)} (s : Table d)

theorem blend {x y : V} {i} (a : d.onFace i x) (b : d.onFace i y) :
    ∃ z, d.onFace i z ∧ ∀ j, d.onFace j z → d.onFace j x ∧ d.onFace j y := by
  let z := (2:ℝ)⁻¹ • (x+y)
  have u (j) : dot (d.plane j) z = (2:ℝ)⁻¹ * (dot (d.plane j) x + dot (d.plane j) y) := by
    exact (mul _ _ _).trans (by rw [plus])
  have hz : d.contains z := by
    intro j
    rw [u]
    linarith [a.1 j,b.1 j]
  refine ⟨z,⟨hz,by rw [u,a.2,b.2];ring⟩,fun j h => ?_⟩
  have eq := h.2
  rw [u] at eq
  exact ⟨⟨a.1,by linarith [b.1 j,a.1 j]⟩,⟨b.1,by linarith [a.1 j,b.1 j]⟩⟩

include s
theorem occurs (f : Face n) : ∃ x ∈ vertices n, f ∈ corners x := by
  cases f with
  | none => exact ⟨core n 0,core_mem ..,List.mem_cons_self⟩
  | some h =>
    obtain ⟨x,hx,a,_⟩ := corner_kept s.positive h
    exact ⟨x,hx,a⟩

theorem separate {i j : Fin (n+17)} (h : j ≠ i) :
    ∃ p, d.onFace i p ∧ ¬d.onFace j p := by
  obtain ⟨x,hx,a⟩ := s.occurs (face (n:=n) i)
  have nm : face (n:=n) i ≠ face (n:=n) j := by
    intro eq
    exact h (by simpa using congrArg number eq.symm)
  have e : ∃ y ∈ vertices n, face i ∈ corners y ∧ face j ∉ corners y := by
    by_cases b : face (n:=n) j ∈ corners x
    · obtain ⟨y,hy,off,keep⟩ := corner_next s.positive hx b
      exact ⟨y,hy,keep _ a nm,off⟩
    exact ⟨x,hx,a,b⟩
  obtain ⟨y,hy,on',off⟩ := e
  exact ⟨s.atPoint y,by simpa using (s.meets hy _).mpr on',
    by simpa using mt (s.meets hy _).mp off⟩

theorem facet (i : Fin (n+17)) : ∃ p, d.inside i p := by
  have make (F : Finset (Fin (n+17))) : ∃ p, d.onFace i p ∧
      ∀ j ∈ F, j ≠ i → ¬ d.onFace j p := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx,a⟩ := s.occurs (face (n:=n) i)
      exact ⟨_,by simpa using (s.meets hx _).mpr a,by simp⟩
    | @insert j l _ ih =>
      obtain ⟨x,hx,avoid⟩ := ih
      by_cases e : j = i
      · exact ⟨x,hx,fun k hk ne => avoid k ((Finset.mem_insert.mp hk).resolve_left
          (fun h => ne (h.trans e))) ne⟩
      obtain ⟨y,hy,g⟩ := s.separate e
      obtain ⟨z,hz,both⟩ := blend hx hy
      refine ⟨z,hz,fun k hk ne h => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|a
      · exact g (both _ h).2
      exact avoid _ a ne (both _ h).1
  obtain ⟨x,hx,avoid⟩ := make Finset.univ
  exact ⟨x,hx,fun j ne => lt_of_le_of_ne (hx.1 j)
    (fun e => avoid j (Finset.mem_univ _) ne ⟨hx.1,e⟩)⟩

theorem volume : ∃ x, ∀ f, dot (d.plane f) x < d.offset f := by
  obtain ⟨x,hx⟩ := s.facet 0
  obtain ⟨y,hy⟩ := s.facet 1
  refine ⟨(2:ℝ)⁻¹ • (x+y),fun f => ?_⟩
  rw [mul,plus]
  by_cases e : f = 0
  · have m : f ≠ 1 := by rw [e]; exact zero_ne_one
    linarith [hx.1.1 f,hy.2 f m]
  linarith [hy.1.1 f,hx.2 f e]

theorem segment (i : Fin (n+16)) :
    ∃ y, y ≠ d.pin i ∧ ∀ x, x = d.pin i ∨ x = y →
      d.onFace i.succ x ∧ d.onFace (d.tree.parent i) x := by
  let u := some (readIdx i)
  let v := Pattern.parent (readIdx i)
  obtain ⟨x,hx,a,b⟩ := corner_kept s.positive (readIdx i)
  have other : ∃ f ∈ corners x, u ≠ f ∧ v ≠ f := by
    have h := Pattern.simple hx s.positive
    by_contra! bad
    have sub : corners x ⊆ [u,v] := by
      intro f hf
      by_cases e : u = f
      · simp [e]
      simp [bad f hf e]
    have len := List.Nodup.length_le_of_subset h sub
    exact absurd len (by simp [corners])
  obtain ⟨f,hf,nu,nv⟩ := other
  obtain ⟨z,hz,off,keep⟩ := corner_next s.positive hx hf
  have pair {w} (hw : w ∈ vertices n) (hu : u ∈ corners w) (hv : v ∈ corners w) :
      d.onFace i.succ (s.atPoint w) ∧ d.onFace (d.tree.parent i) (s.atPoint w) := by
    rw [s.fixed]
    have eq : i.succ = number u := by simp [u,number]
    rw [eq]
    exact ⟨(s.meets hw u).mpr hu,(s.meets hw v).mpr hv⟩
  have pin : d.onFace i.succ (d.pin i) ∧ d.onFace (d.tree.parent i) (d.pin i) :=
    ⟨⟨s.pins i,d.child i⟩,⟨s.pins i,d.parent i⟩⟩
  by_cases e : s.atPoint x = d.pin i
  · refine ⟨s.atPoint z,?_,fun q h => ?_⟩
    · intro ez
      have atx := (s.meets hx _).mpr hf
      rw [e,← ez] at atx
      exact off ((s.meets hz _).mp atx)
    rcases h with rfl|rfl
    · exact pin
    exact pair hz (keep u a nu) (keep v b nv)
  refine ⟨s.atPoint x,e,fun q h => ?_⟩
  rcases h with rfl|rfl
  · exact pin
  exact pair hx a b

theorem input : d.Input where
  volume := s.volume
  bounded := bounded s.all_forms
  facets := s.facet
  vertices := by
    refine ⟨s.points,s.exact_vertices,?_⟩
    intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(s.locate x).1,(s.locate x).2.1,(s.locate x).2.2,rfl⟩
  hinges := s.segment

end
end Bloom.Plan.Table
