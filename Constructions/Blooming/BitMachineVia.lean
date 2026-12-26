import Blooming.BitMachineSample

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

theorem Pieces.via {x : X → A} {P : (X → A) → Prop} {Q : (Y → A) → Prop}
    (a : Pieces w P x) (g : Y → X) (e : Fast v (fun y => w (g y)))
    (k : ∀ f, P f → Q (fun y => f (g y))) : Pieces v Q (fun y => x (g y)) := by
  induction a with
  | leaf u => exact .leaf (k _ u)
  | @branch c _ u t h _ _ i j =>
    let d : DecidablePred (fun y => c (g y)) := fun _ => inferInstance
    exact Pieces.branch (h.via g e) i j

theorem Poly.via {p : X → Polynomial ℝ} (a : Poly w l p)
    (g : Y → X) (e : Fast v (fun y => w (g y))) :
    Poly v (fun y => l (g y)) (fun y => p (g y)) := by
  obtain ⟨q,h,u⟩ := a
  refine ⟨fun y => q (g y),⟨?_,?_⟩,fun y => u (g y)⟩
  · exact Pieces.via h.cap g e (by rintro _ ⟨z,rfl⟩;exact ⟨z,rfl⟩)
  intro i
  exact Pieces.via (h.coeff i) g e (fun _ ok => ok.via g e)

variable {q : X → List Test} {tag : RowTag q}

theorem Rows.witness {p : Y → Polynomial ℝ} (r : Rows w q tag l)
    (s : SignAccess) (d : Dictionary w l)
    (f : Y → X) (link : Fast v (fun y => w (f y)))
    (a : Poly v (fun y => l (f y)) p) (b : ∀ y, (p y).natDegree ≤ 63) :
    Can v (fun y => Turn.witness (p y) (q (f y))) := by
  apply Can.change _ (fun y => (short _ _ (b y)).symm)
  refine Can.every (n:=fun y => (q (f y)).length) (tag:=fun y => tag (f y))
    (r.generate.via f link)
    (fun y iset => Turn.witness (p y) (iset.map (q (f y)).get)) 63 ?_
  intro Z u g hg iset ix
  have route := link.via g hg
  have dict := Fast.via d (fun z => f (g z)) route
  have phi : Valid u (fun z => l (f (g z))) (fun z => Formula.all (iset.map
      (fun i => Formula.encode ((q (f (g z))).get (i z))))) := by
    apply Valid.all dict
    intro i hi
    exact (r.select (fun z => ⟨f (g z),i z⟩) (route.pair (ix i hi))).valid dict
  apply (phi.testRoots s dict (a.via g hg)).change
  intro z
  simp only [Turn.witness,Formula.all_ok,List.forall_mem_map]

end
end Bloom.Search.Binary.Turn
