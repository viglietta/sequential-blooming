import BloomRay

namespace Bloom.Checking.Geometry
open Bloom Spatial
noncomputable section
variable {n : Nat} {a : Scheme n} {d : Solid n}

theorem of_input (rep : Search.Represents a.packet d) (h : d.Input)
    (listed : ∀ p, p ∈ a.vertices.map Target.real ↔ d.vertex p) : Valid a := by
  have al : Aligned a d := rep.form
  have vert (i : Index a) : d.vertex (atV a i) :=
    (listed _).mp (listed_iff.mpr ⟨i,rfl⟩)
  have contained (i : Index a) := (al.feasible _).mpr (vert i).1
  have extremum (p : V) (hp : inside a p) (k : Fin 3) (b : ℝ) :
      ∃ i, keeps a p (atV a i) ∧ b * coord k p ≤ b * coord k (atV a i) := by
    obtain ⟨q,hq,s,w⟩ := supporting_vertex h ((al.feasible _).mp hp) k b
    obtain ⟨i,rfl⟩ := listed_iff.mp ((listed q).mpr hq)
    exact ⟨i,(al.preserve hp (contained i)).mpr s,w⟩
  refine ⟨?_,?_,contained,fun i => (al.extreme (contained i)).mp (vert i),?_,?_,
    ?_⟩
  · obtain ⟨p,hp⟩ := h.volume
    exact ⟨p,fun f => (al.pos _ _).mpr (hp f)⟩
  · intro f
    obtain ⟨p,u,m⟩ := h.facets f
    exact ⟨p,(al.zero _ _).mpr u.2,fun g ne => (al.pos _ _).mpr (m g ne)⟩
  · intro p hp k
    simpa using extremum p hp k 1
  · intro p hp k
    simpa using extremum p hp k (-1)
  · intro i
    obtain ⟨y,ne,hy⟩ := h.hinges i
    obtain ⟨⟨insidePin,child⟩,_,parent⟩ := hy _ (.inl rfl)
    obtain ⟨u,w⟩ := hy _ (.inr rfl)
    obtain ⟨k,nk⟩ := coord_ne ne
    have direction : ∃ b : ℝ, b * coord k (d.pin i) < b * coord k y := by
      rcases lt_or_gt_of_ne nk with neg|pos
      · exact ⟨-1,by simpa using neg⟩
      exact ⟨1,by simpa using pos⟩
    obtain ⟨b,better⟩ := direction
    obtain ⟨q,hq,s,le⟩ := supporting_vertex h u.1 k b
    obtain ⟨j,rfl⟩ := listed_iff.mp ((listed q).mpr hq)
    have pin : toV (a.pin i) = d.pin i := rep.pin i
    have tree : a.packet.tree.parent i = d.tree.parent i := by rw [rep.tree]
    rw [pin,tree]
    refine ⟨(al.feasible _).mpr insidePin,(al.zero _ _).mpr child,(al.zero _ _).mpr parent,
      j,?_,(al.zero _ _).mpr (s _ u).2,(al.zero _ _).mpr (s _ w).2⟩
    intro e
    rw [e] at le
    exact better.not_ge le

end
end Bloom.Checking.Geometry
