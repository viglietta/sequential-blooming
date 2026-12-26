import Blooming.LayerFace
import Blooming.BitMachineSolve

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → Job} {f g : ∀ x, Face (j x).n} {m : Mode}

theorem solve_join (m : Mode) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f)
    (hg : Idx w g) {a : X → List Row} (h : Sheets w a)
    (mem : ∀ x, a x ∈ distinction (j x).d.packet m (j x).s (j x).i (f x) (g x)) :
    Can w (fun x => violates (joined (j x) m (f x) (g x) (a x))) := by
  apply Rows.solve (bundle (m:=m) hj _ (joined_ok m hj hf hg h)) (Job.dictionary hj)
  intro x
  exact (mem_raw ..).mpr ⟨f x,g x,List.mem_map.mpr ⟨_,mem x,rfl⟩⟩

def allowed (j : Job) (f g : Face j.n) :=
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
end Bloom.Search.RealSpace.Radical.Layer
