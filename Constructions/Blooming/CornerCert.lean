import Blooming.CornerHull
import Blooming.CornerTable
import Blooming.CornerDistinct

namespace Bloom.Plan
open Spatial Spatial.Corner Target Pattern
noncomputable section
variable {n : Nat} {d : Solid (n+16)}

structure Table (d : Solid (n+16)) where
  positive : 0 < n
  fixed : d.tree = Pattern.tree n
  locate : Triple n → PointQ
  tight : ∀ x ∈ vertices n, ∀ f ∈ corners x,
    dot (d.plane (number f)) (real (locate x)) = d.offset (number f)
  slack : ∀ x ∈ vertices n, ∀ f ∉ corners x,
    dot (d.plane (number f)) (real (locate x)) < d.offset (number f)
  pins : ∀ i, d.contains (d.pin i)

namespace Table
variable (s : Table d)
def atPoint (x : Triple n) := real (s.locate x)
def points := (vertices n).map s.atPoint

theorem valid {x} (h : x ∈ vertices n) : d.contains (s.atPoint x) := by
  intro i
  let f := face (n:=n) i
  have e : number f = i := number_face _
  rw [← e]
  by_cases a : f ∈ corners x
  · exact (s.tight x h f a).le
  exact (s.slack x h f a).le

theorem meets {x} (h : x ∈ vertices n) (f) :
    d.onFace (number f) (s.atPoint x) ↔ f ∈ corners x := by
  refine ⟨fun r => ?_,fun a => ⟨s.valid h,s.tight _ h _ a⟩⟩
  by_contra bad
  exact (s.slack x h f bad).ne r.2

theorem along {x} (h : x ∈ vertices n) {i j k : Face n}
    (a : i ∈ corners x) (b : j ∈ corners x) (c : k ∈ corners x)
    (ji : j ≠ i) (ki : k ≠ i) :
    ∃ u ∈ s.points, dot (d.plane (number i)) (u-s.atPoint x) < 0 ∧
      dot (d.plane (number j)) (u-s.atPoint x) = 0 ∧
      dot (d.plane (number k)) (u-s.atPoint x) = 0 := by
  obtain ⟨y,hy,ny,stay⟩ := corner_next s.positive h a
  refine ⟨_,List.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
  simp only [atPoint,Solid.dot_diff,s.tight _ h _ a,s.tight _ h _ b,s.tight _ h _ c,
    s.tight _ hy _ (stay j b ji),s.tight _ hy _ (stay k c ki),sub_self]
  exact ⟨sub_neg.mpr (s.slack _ hy _ ny),trivial,trivial⟩

theorem basis {x} (h : x ∈ vertices n) :
    ∃ i j k, d.onFace i (s.atPoint x) ∧ d.onFace j (s.atPoint x) ∧ d.onFace k (s.atPoint x) ∧
      ∃ u ∈ s.points, ∃ v ∈ s.points, ∃ w ∈ s.points,
        Corner.Basis (d.plane i) (d.plane j) (d.plane k)
          (u-s.atPoint x) (v-s.atPoint x) (w-s.atPoint x) := by
  have g := Pattern.simple h s.positive
  simp only [corners,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at g
  have a : x.1 ∈ corners x := by simp [corners]
  have b : x.2.1 ∈ corners x := by simp [corners]
  have c : x.2.2 ∈ corners x := by simp [corners]
  obtain ⟨u,hu,au,bu,cu⟩ := s.along h a b c (Ne.symm g.1.1) (Ne.symm g.1.2)
  obtain ⟨v,hv,bv,av,cv⟩ := s.along h b a c g.1.1 (Ne.symm g.2.1)
  obtain ⟨w,hw,cw,aw,bw⟩ := s.along h c a b g.1.2 g.2.1
  exact ⟨_,_,_,(s.meets h _).mpr a,(s.meets h _).mpr b,(s.meets h _).mpr c,
    u,hu,v,hv,w,hw,au,bv,cw,av,aw,bu,bw,cu,cv⟩

theorem vertices_valid (p) (h : p ∈ s.points) : d.vertex p := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,_,_,a,b,c,_,_,_,_,_,_,r⟩ := s.basis hx
  exact extreme r a b c

theorem hasPoint : s.points.toFinset.Nonempty := by
  exact ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨core n 0,core_mem ..,rfl⟩)⟩

theorem all_forms : Covers d s.points := by
  intro l
  obtain ⟨p,hp,top⟩ := Finset.exists_max_image s.points.toFinset (dot l) s.hasPoint
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨i,j,k,a,b,c,u,hu,v,hv,w,hw,r⟩ := s.basis hx
  refine ⟨_,List.mem_toFinset.mp hp,fun q hq => ?_⟩
  have at_most {f} (hf : d.onFace f (s.atPoint x)) :
      dot (d.plane f) (q-s.atPoint x) ≤ 0 := by
    rw [Solid.dot_diff,hf.2]
    exact sub_nonpos.mpr (hq _)
  have improve {z} (hz : z ∈ s.points) : dot l (z-s.atPoint x) ≤ 0 := by
    rw [Solid.dot_diff]
    exact sub_nonpos.mpr (top z (List.mem_toFinset.mpr hz))
  have h := r.dual (at_most a) (at_most b) (at_most c) (improve hu) (improve hv) (improve hw)
  rw [Solid.dot_diff] at h
  exact sub_nonpos.mp h

theorem exact_vertices (p) : p ∈ s.points ↔ d.vertex p :=
  exhaustive s.vertices_valid s.all_forms _

def shape : Shape (n:=n) d where
  positive := s.positive
  fixed := s.fixed
  locate := s.locate
  distinct x hx y hy e := corner_distinct s.positive hx hy (fun f => by
    rw [← s.meets hx f,← s.meets hy f,atPoint,atPoint,e])
  complete := s.exact_vertices
  faces x hx := s.meets hx

end Table
end
end Bloom.Plan
