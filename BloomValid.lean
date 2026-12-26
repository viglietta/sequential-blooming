import BloomBuild
import BloomNecessity

namespace Bloom.Checking.Geometry
open Bloom Spatial
noncomputable section
variable {n : Nat} {a : Scheme n} {d : Solid n}

namespace Valid
variable (h : Valid a)
include h

theorem bounded : ∃ r : ℝ, ∀ p, inside a p → Spatial.sq p ≤ r := by
  obtain ⟨x,g⟩ := h.volume
  obtain ⟨i,_⟩ := h.high x (fun f => (g f).le) 0
  obtain ⟨j,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset (Index a))
    (fun i => Spatial.sq (atV a i)) ⟨i,Finset.mem_univ i⟩
  let r := Spatial.sq (atV a j)
  have bound (v : Index a) (k : Fin 3) : coord k (atV a v) * coord k (atV a v) ≤ r :=
    coord_bound _ (best _ (Finset.mem_univ v)) _
  refine ⟨r+r+r,?_⟩
  intro p hp
  have sq (k : Fin 3) : coord k p * coord k p ≤ r := by
    rcases le_total 0 (coord k p) with pos|neg
    · obtain ⟨v,_,le⟩ := h.high p hp k
      exact le_trans (mul_self_le_mul_self pos le) (bound v k)
    · obtain ⟨v,_,le⟩ := h.low p hp k
      have t := mul_self_le_mul_self (neg_nonneg.mpr neg) (neg_le_neg le)
      rw [neg_mul_neg,neg_mul_neg] at t
      exact le_trans t (bound v k)
  exact add_le_add (add_le_add (sq 0) (sq 1)) (sq 2)

theorem vertex_list (al : Aligned a d) (p : V) :
    p ∈ a.vertices.map Target.real ↔ d.vertex p := by
  rw [listed_iff]
  constructor
  · rintro ⟨i,rfl⟩
    exact (al.extreme (h.contained i)).mpr (h.extreme i)
  · intro m
    have hp := (al.feasible _).mpr m.1
    obtain ⟨i,t,_⟩ := h.high p hp 0
    exact ⟨i,((al.extreme hp).mp m _ (h.contained i) t).symm⟩

theorem input (rep : Search.Represents a.packet d) : d.Input := by
  have al : Aligned a d := rep.form
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := h.volume
    exact ⟨p,fun f => (al.pos f _).mp (hp f)⟩
  · obtain ⟨r,hr⟩ := h.bounded
    exact ⟨r,fun p t => hr p ((al.feasible _).mpr t)⟩
  · intro f
    obtain ⟨p,eq,hp⟩ := h.facets f
    have u : inside a p := by
      intro g
      by_cases same : g = f
      · rw [same,eq]
      · exact (hp g same).le
    exact ⟨p,⟨(al.feasible _).mp u,(al.zero f p).mp eq⟩,fun g t => (al.pos _ _).mp (hp g t)⟩
  · refine ⟨_,h.vertex_list al,?_⟩
    intro p m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact ⟨v.1,v.2.1,v.2.2,rfl⟩
  · intro i
    obtain ⟨u,v,w,j,diff,r,t⟩ := h.hinges i
    have pin : d.pin i = toV (a.pin i) := (rep.pin i).symm
    have tree : d.tree.parent i = a.packet.tree.parent i := by rw [rep.tree]
    rw [pin,tree]
    refine ⟨atV a j,diff,?_⟩
    rintro _ (rfl | rfl)
    · exact ⟨⟨(al.feasible _).mp u,(al.zero _ _).mp v⟩,(al.feasible _).mp u,(al.zero _ _).mp w⟩
    have c := (al.feasible _).mp (h.contained j)
    exact ⟨⟨c,(al.zero _ _).mp r⟩,c,(al.zero _ _).mp t⟩

end Valid

theorem valid_iff (a : Scheme n) : Valid a ↔ Admissible a.packet a.vertices := by
  constructor
  · intro v
    obtain ⟨d,rep⟩ := v.assemble
    exact ⟨d,rep,v.input rep,v.vertex_list rep.form⟩
  · rintro ⟨d,rep,h,listed⟩
    exact of_input rep h listed

end
end Bloom.Checking.Geometry
