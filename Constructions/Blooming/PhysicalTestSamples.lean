import Blooming.PhysicalTestProjection
import Blooming.PhysicalTestBand

namespace Bloom.PhysicalTest
noncomputable section
open Spatial

variable {n : Nat} {d : Solid n} {s : Fin n → Time} {a b : Fin (n+1)}
    {r : Cert.Row ℝ} {ε : ℝ}

def replace (r : Cert.Row ℝ) (x y : R3) (f : R3 → R3) : Cert.Row ℝ :=
  ⟨x,y,f r.p,f r.q,f r.r,r.tail.map f⟩

theorem replace_edges (r : Cert.Row ℝ) (x y : R3) (f : R3 → R3) :
    (replace r x y f).edges = r.edges.map (Prod.map f f) := by
  rw [Cert.Row.edges,Cert.Row.edges,← List.zip_map]
  simp [replace]

private theorem endpoints {u v : R3} (m : (u,v) ∈ r.edges) :
    u ∈ vertices r ∧ v ∈ vertices r := by
  obtain ⟨x,y⟩ := List.of_mem_zip m
  refine ⟨x,?_⟩
  simp only [vertices,List.mem_append,List.mem_cons] at y ⊢
  aesop

structure Samples (d : Solid n) (s : Fin n → Time) (a b : Fin (n+1))
    (ε : ℝ) (r : Cert.Row ℝ) : Prop where
  distinct : a ≠ b
  first : Close d s a ε r.x
  second : Close d s a ε r.y
  target : ∀ p ∈ vertices r, Close d s b ε p

theorem assemble (u : Samples d s a b ε r) :
    ∃ p : Cert.Row ℝ, Placed d s a b p ∧ Near ε p r := by
  classical
  obtain ⟨ne,⟨x,X,xl⟩,⟨y,Y,yl⟩,target⟩ := u
  let _ : Nonempty R3 := ⟨x⟩
  unfold Close at target
  choose! f sample bound using target
  refine ⟨replace r x y f,⟨ne,X,Y,?_⟩,?_,?_⟩
  · intro p m
    change p ∈ (vertices r).map f at m
    obtain ⟨v,z,rfl⟩ := List.mem_map.mp m
    exact sample v z
  · exact max_lt xl (max_lt yl (max_lt (bound r.p (by simp [vertices]))
      (max_lt (bound r.q (by simp [vertices])) (bound r.r (by simp [vertices])))))
  · intro e m
    rw [replace_edges] at m
    obtain ⟨⟨i,j⟩,h,rfl⟩ := List.mem_map.mp m
    have l := endpoints h
    exact ⟨(i,j),h,max_lt (bound _ l.1) (bound _ l.2)⟩

theorem Samples.witness {x : Pose n} {i : Fin n} {w : Time}
    (u : Samples d (time.sweep x i w) a b ε r) : Witness d x i ε r := by
  obtain ⟨p,g,h⟩ := assemble u
  exact ⟨w,a,b,p,g,h⟩

end
end Bloom.PhysicalTest
