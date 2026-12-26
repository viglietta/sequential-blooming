import Blooming.RealizeFanBlock

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

def hitSource (k : Fin 5) : Flag := if k.val < 2 then .A else .B
def hitTime (k : Fin 5) : ℝ :=
  match k.val with
  | 2 => 3/5
  | 3 => 1/5
  | 4 => 1
  | _ => 0

theorem schedule (k : Fin 5) (v : Point) :
    route (tower k).src = [hitSource k] ∧
    refTime v (tower k).setting (oldFace (hitSource k)) = hitTime k ∧
    refTime v (tower k).setting .P = (if k = 1 then 2/125 else 0) ∧
    refTime v (tower k).setting .C = (if k = 0 then 3/4 else 0) := by
  fin_cases k
  · refine ⟨rfl,rfl,rfl,?_⟩
    change (((3:Int):ℝ)/((4:Int):ℝ)) = 3/4
    norm_num
  · refine ⟨rfl,rfl,?_,rfl⟩
    change (((2:Int):ℝ)/((125:Int):ℝ)) = 2/125
    norm_num
  · refine ⟨rfl,?_,rfl,rfl⟩
    change (((3:Int):ℝ)/((5:Int):ℝ)) = 3/5
    norm_num
  · refine ⟨rfl,?_,rfl,rfl⟩
    change (((1:Int):ℝ)/((5:Int):ℝ)) = 1/5
    norm_num
  · exact ⟨rfl,Int.cast_one,rfl,rfl⟩

theorem meet {k : Fin 5} {z : Flag → ℝ} (e : Reaches v k (z .V) (z .Q))
    (s : z (hitSource k) = hitTime k)
    (p : z .P = (if k = 1 then 2/125 else 0))
    (c : z .C = (if k = 0 then 3/4 else 0)) : Meets v k z := by
  obtain ⟨a,u,g,d⟩ := schedule k v
  refine ⟨e,?_,?_⟩
  · intro l m ne
    simp only [spinePrefix,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact p.trans g.symm
    · contradiction
    · exact c.trans d.symm
  · intro l m _
    rw [a,List.mem_singleton] at m
    subst l
    exact s.trans u.symm

variable {σ : Settings}
theorem low (v : Point) (e : Trace.Prep σ) (q : σ .Q = false) :
    Meets v 0 (pulse σ .C (3/4)) ∧ Meets v 1 (pulse σ .P (2/125)) := by
  obtain ⟨a,_,p⟩ := Trace.locked e.1.1 e.1.2
  obtain ⟨c,u⟩ := e.2
  constructor
  · apply meet
    · simpa [pulse,q,u] using closed v (k:=0) (.inl rfl)
    · change pulse σ .C _ .A = 0
      simp [pulse,a]
    · simp [pulse,p]
    · rfl
  · apply meet
    · simpa [pulse,q,u] using closed v (k:=1) (.inr rfl)
    · change pulse σ .P _ .A = 0
      simp [pulse,a]
    · rfl
    · simp [pulse,c]

variable (box : Cert.Brackets bounds v)
include box

theorem high (p : σ .P = false) (c : σ .C = false) (u : σ .V = true) :
    (σ .Q = false → Meets v 2 (pulse σ .B (3/5))) ∧
    (σ .Q = true → Meets v 3 (pulse σ .B (1/5))) := by
  constructor
  · intro q
    apply meet
    · simpa [pulse,q,u] using mid box
    · rfl
    · simp [pulse,p]
    · simp [pulse,c]
  · intro q
    apply meet
    · simpa [pulse,q,u] using full box
    · rfl
    · simp [pulse,p]
    · simp [pulse,c]

theorem barrier (e : Trace.Prep σ) :
    ∃ r : Time, Meets v 4 (pulse σ .V r.val) := by
  obtain ⟨_,_,p⟩ := Trace.locked e.1.1 e.1.2
  have b := e.1.2
  have c := e.2.1
  let q : ℝ := if σ .Q then 1 else 0
  have a := bounds24 box
  have h : 0 ≤ q * smallTurn v ∧ q * smallTurn v < reachTurn v 4 := by
    unfold q
    cases σ .Q
    · simp [a.1.trans a.2.1]
    · simp [a.1.le,a.2.1]
  obtain ⟨r,t⟩ := intermediate box h.1 h.2
  refine ⟨r,meet ?_ ?_ ?_ ?_⟩
  · exact t
  · change pulse σ .V _ .B = 1
    simp [pulse,b]
  · simp [pulse,p]
  · simp [pulse,c]

end
end Bloom.Realize
