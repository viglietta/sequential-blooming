import EndLayers
import FlatNet
import Blooming.BitMachineSolve

namespace Bloom.Search.Binary.Turn
open RealSpace Gen RealSpace.Radical.Uniform Polynomial Spatial
noncomputable section
variable {D : Type} {w : D → Complexity.Word} {l : D → List ℚ}
    {q : D → List Test} {tag : RowTag q}

theorem endpoint_witness (q : List Test) :
    witness (Polynomial.X - 1) q ↔ (FlatNet.endpoint q).succeeds = true := by
  rw [FlatNet.endpoint_ok]
  have roots : (Polynomial.X - 1 : ℝ[X]).roots.toFinset = {1} := by
    simpa only [map_one,Multiset.toFinset_singleton] using
      congrArg Multiset.toFinset (Polynomial.roots_X_sub_C (1:ℝ))
  rw [witness,roots]
  simp only [Finset.mem_singleton,exists_eq_left,Set.mem_Icc,zero_le_one,
    le_refl,and_self,true_and]
  exact forall_congr' fun u => forall_congr' fun _ => Formula.encode_ok u time.finish

theorem Rows.solveEnd (r : Rows w q tag l) (d : Dictionary w l) :
    Can w (fun x => (FlatNet.endpoint (q x)).succeeds = true) := by
  have h := r.witness sign_access d id (Fast.self w)
    ((Poly.indet d).sub (Poly.one d))
    (fun _ => (natDegree_sub_le ..).trans (by simp))
  exact h.change fun _ => endpoint_witness _
end
end Bloom.Search.Binary.Turn


namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → EndJob} {f g : ∀ x, Face (j x).n} {m : Mode}

theorem solve_join (m : Mode) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f)
    (hg : Idx w g) {a : X → List Row} (h : Sheets w a)
    (mem : ∀ x, a x ∈ distinction (j x).d.packet m (j x).s (j x).i (f x) (g x)) :
    Can w (fun x => violates (joined (j x) m (f x) (g x) (a x))) := by
  apply Rows.solveEnd (bundle (m:=m) hj _ (joined_ok m hj hf hg h)) (EndJob.dictionary hj)
  intro x
  exact (mem_raw ..).mpr ⟨f x,g x,List.mem_map.mpr ⟨_,mem x,rfl⟩⟩

def allowed (j : EndJob) (f g : Face j.n) :=
  cost j.d.packet j.i f + cost j.d.packet j.i g ≤ 2

theorem strict_ok (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) (hg : Idx w g)
    (e : ∀ x, allowed (j x) (f x) (g x)) :
    Can w (fun x => bad (j x) .strict (f x) (g x)) := by
  unfold allowed at e
  have s (i : Fin 3 × Bool) := solve_join .strict hj hf hg
    (a:=fun x => offsetTest (j x) (f x) (g x) i) (offset_ok i hj hf hg) (by
    intro x
    rw [distinction,ite_eq_left (e x),six]
    exact ⟨i,rfl⟩)
  apply (Can.exists_fin s).change
  intro x
  rw [bad,distinction,ite_eq_left (e x)]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,(six ..).mpr ⟨i,rfl⟩,h⟩
  rintro ⟨z,h,g⟩
  obtain ⟨i,rfl⟩ := (six ..).mp h
  exact ⟨i,g⟩

theorem weak_ok (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) (hg : Idx w g)
    (e : ∀ x, f x ≠ g x) :
    Can w (fun x => bad (j x) .weak (f x) (g x)) := by
  have s := solve_join .weak hj hf hg (a:=fun _ => []) (fun _ _ => .nil) (by
    intro x
    rw [distinction,ite_eq_right (e x)]
    exact List.mem_cons_self)
  apply s.change
  intro x
  simp [bad,distinction,e x]

theorem pair_ok (m : Mode) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f)
    (hg : Idx w g) : Can w (fun x => bad (j x) m (f x) (g x)) := by
  cases m
  · apply enabled (limited hj hf hg)
    · exact strict_ok (hj.via Subtype.val (Fast.self _)) (hf.via Subtype.val (Fast.self _))
        (hg.via Subtype.val (Fast.self _)) (fun x => x.property)
    intro x h
    by_contra e
    simp [bad,distinction,e] at h
  have ne : Can w (fun x => f x ≠ g x) := (Can.bit (same hf hg)).not.change (fun _ => by simp)
  apply enabled ne
  · exact weak_ok (hj.via Subtype.val (Fast.self _)) (hf.via Subtype.val (Fast.self _))
      (hg.via Subtype.val (Fast.self _)) (fun x => x.property)
  intro x h e
  simp [bad,distinction,e] at h

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → EndJob} {f g : ∀ x, Face (j x).n} {m : Mode}

def endpointSolve {n : Nat} (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :=
  (systems r m s i).any fun q => (FlatNet.endpoint q).succeeds

theorem exactSpace (m : Mode) (hj : Fast w (fun x => (j x).word)) :
    Can w (fun x => endpointSolve (j x).d.packet m (j x).s (j x).i = true) := by
  let n x := (j x).n + 1
  let k (x : Mark n) := n x.1
  let u (x : Mark k) := j x.1.1
  have h := pair_ok (j:=u) (f:=fun x => x.1.2) (g:=fun x => x.2) m
    ((hj.lift n).lift k) ((idx w n).lift k) (idx (more w n) k)
  have s : Len w n := (EndJob.size hj).add (Len.const 1)
  apply (bounded s (bounded (s.lift n) h)).change
  intro x
  simp only [endpointSolve,List.any_eq_true,systems,List.mem_map,mem_raw,clauses]
  constructor
  · rintro ⟨a,b,z,hz,t⟩
    exact ⟨_,⟨_,⟨a,b,_,hz,rfl⟩,rfl⟩,t⟩
  rintro ⟨_,⟨_,⟨a,b,z,hz,rfl⟩,rfl⟩,t⟩
  exact ⟨a,b,z,hz,t⟩

end
end Bloom.Search.RealSpace.Radical.EndpointLayer
