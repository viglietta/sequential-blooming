import Blooming.MeshCertWitness

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Mesh.Frame (Plane vertexOn)

inductive New (n : Nat) where
  | strip (i : Fin n) (side : Bool)
  | cap

def New.triple : New n → Triple n
  | .strip i true => rowC i
  | .strip i false => rowW i
  | .cap => (Pattern.label .C,W,F n le_rfl)

def New.place (f : Frame n) (a κ : ℝ) : New n → Point
  | .strip i s => f.corner a κ i s
  | .cap => ⟨830,f.foot a,f.height n 830 (f.foot a)⟩

def New.incident : New n → Plane n → Prop
  | .strip i s => vertexOn i s
  | .cap => fun g => match g with
    | .data j => j.val = n
    | _ => True

def name : Plane n → Face n
  | .side => Pattern.label .C
  | .endPlane => W
  | .data j => F j.val (Nat.le_of_lt_succ j.isLt)

theorem same {k l : Nat} {j : k ≤ n} {m : l ≤ n} :
    F k j = F l m ↔ k = l := by
  simp only [F];split <;> split <;> simp <;> omega

theorem noC {k : Nat} {j : k ≤ n} : F k j ≠ Pattern.label .C := by
  unfold F;split <;> simp

theorem noW {k : Nat} {j : k ≤ n} : F k j ≠ W := by
  unfold F;split <;> simp

theorem hasSlot {k : Nat} {j : k ≤ n} {i : Fin n} : F k j = panel i ↔ k = i.val+1 :=
  same (l:=i.val+1) (m:=i.isLt)

theorem New.labels (x : New n) (g : Plane n) :
    name g ∈ corners x.triple ↔ x.incident g := by
  rcases x with ⟨i,s⟩|_
  · cases s <;> cases g <;>
      simp [triple,name,corners,rowC,rowW,incident,vertexOn,Ne.symm noC,Ne.symm noW,hasSlot]
  · cases g <;> simp [triple,name,corners,incident]

theorem New.local_only (x : New n) {g : Face n} (h : g ∈ corners x.triple) :
    ∃ u : Plane n, name u = g := by
  have labelAt (k : Nat) (l : k ≤ n) : ∃ u : Plane n, name u = F k l :=
    ⟨.data ⟨k,Nat.lt_succ_of_le l⟩,rfl⟩
  rcases x with ⟨i,s⟩|_
  · have m : g = Pattern.label .C ∨ g = W ∨ g = F i.val i.isLt.le ∨ g = panel i := by
      cases s <;> simp [triple,rowC,rowW,corners] at h <;> tauto
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨.side,rfl⟩
    · exact ⟨.endPlane,rfl⟩
    · exact labelAt _ _
    · exact labelAt (i.val+1) i.isLt
  · simp [triple,corners] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨.side,rfl⟩
    · exact ⟨.endPlane,rfl⟩
    · exact labelAt _ _

def old (n : Nat) (i : Fin 29) := core n ⟨i.val,by omega⟩

theorem old_fixed (i : Fin 29) (j : Fin n) : panel j ∉ corners (old n i) := by
  fin_cases i <;> simp [old,core,fixed,corners]

theorem divide {x : Triple n} (m : x ∈ vertices n) :
    (∃ j : Fin 29, x = old n j) ∨ (∃ i : New n, x = i.triple) := by
  simp only [vertices,List.mem_append,List.mem_map] at m
  rcases m with (h|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp h
    have h : k < 30 := hk
    by_cases e : k < 29
    · exact .inl ⟨⟨k,e⟩,rfl⟩
    · have : k = 29 := by omega
      subst k;exact .inr ⟨.cap,rfl⟩
  · exact .inr ⟨.strip i true,rfl⟩
  · exact .inr ⟨.strip i false,rfl⟩

end
end Bloom.Plan.MeshCert
