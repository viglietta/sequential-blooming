import Blooming.BitMachineFactor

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

theorem Data.key {u : X → Test} (a : Data w l u) (d : Dictionary w l) (k : Key) :
    Poly w l (fun x => atKey (u x) k) ∧
    ∀ x, (atKey (u x) k).natDegree ≤ 16 := by
  have m (x : X) := (u x).value.degree.trans (a.small x).1
  have n (x : X) (j : Fin 14) :=
    (condAt (u x) j).2.degree.trans (cond_small _ (a.small x) j)
  rcases k with ⟨_|_,_|j⟩
  · exact ⟨a.value,m⟩
  · exact ⟨a.gate j j.isLt,fun x => n x j⟩
  · exact ⟨a.value.neg d,fun x => by simpa [atKey] using m x⟩
  exact ⟨(a.gate j j.isLt).neg d,fun x => by simpa [atKey] using n x j⟩

theorem menu_iff (us : List Test) (H : Polynomial ℝ → Prop) :
    (∃ p, Cand us p ∧ H p) ↔ H Polynomial.X ∨ H (Polynomial.X - 1) ∨ H 1 ∨
      ∃ i : Fin us.length, ∃ k, H (atKey (us.get i) k) := by
  constructor
  · rintro ⟨p,h,e⟩
    rcases h with rfl|rfl|rfl|⟨i,k,rfl⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    exact .inr (.inr (.inr ⟨i,k,e⟩))
  rintro (e|e|e|⟨i,k,e⟩)
  · exact ⟨_,.inl rfl,e⟩
  · exact ⟨_,.inr (.inl rfl),e⟩
  · exact ⟨_,.inr (.inr (.inl rfl)),e⟩
  exact ⟨_,.inr (.inr (.inr ⟨i,k,rfl⟩)),e⟩

variable {q : X → List Test} {tag : RowTag q}

theorem Rows.choose (r : Rows w q tag l) (d : Dictionary w l) (f : Y → X)
    (link : Fast v (fun y => w (f y))) (H : Y → Polynomial ℝ → Prop)
    (k : ∀ {Z : Type} (u : Z → Word) (g : Z → Y), Fast u (fun z => v (g z)) →
      ∀ p : Z → Polynomial ℝ, Poly u (fun z => l (f (g z))) p →
      (∀ z, (p z).natDegree ≤ 16) → Can u (fun z => H (g z) (p z))) :
    Can v (fun y => ∃ p, Cand (q (f y)) p ∧ H y p) := by
  have dict := Fast.via d f link
  have x := Poly.indet dict
  have one := Poly.one dict
  have a := k v id (Fast.self _) _ x (by simp)
  have b := k v id (Fast.self _) _ (x.sub one)
    (fun _ => (natDegree_sub_le ..).trans (by simp))
  have c := k v id (Fast.self _) _ one (by simp)
  let n := fun y => (q (f y)).length
  let t : (y : Y) → Fin (n y) → Word := fun y => tag (f y)
  have row : Can (appendAt v t)
      (fun z => ∃ j, H z.1 (atKey ((q (f z.1)).get z.2) j)) := by
    have first := fstFast v t
    have read := link.via Sigma.fst first
    have data := r.select (fun z : Address n => ⟨f z.1,z.2⟩) (read.pair (sndFast v t))
    apply Can.exists_fin (f:=fun j (z : Address n) => H z.1 (atKey ((q (f z.1)).get z.2) j))
    intro j
    have e := data.key (Fast.via dict Sigma.fst first) j
    exact k _ Sigma.fst first _ e.1 e.2
  exact (a.or (b.or (c.or (Can.any (n:=n) (tag:=t) (r.generate.via f link) row)))).change
    fun y => (menu_iff _ _).symm

end
end Bloom.Search.Binary.Turn
