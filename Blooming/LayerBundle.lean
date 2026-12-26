import Blooming.LayerPair
import Blooming.JobDataCost

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → Job} {f g : ∀ x, Face (j x).n} {m : Mode}

def Sheets (w : X → Word) (s : X → List Row) :=
  ∀ {Y : Type} {v : Y → Word} (e : Y → X), Fast v (fun y => w (e y)) →
    TableOK v (fun y => s (e y))

def labels (q : X → List Test) : RowTag q := fun _ i => rep i.val

theorem rows_of_line {q : X → List Test} {tag : RowTag q}
    (gen : Fast w (fun x => SectionF.RegisteredListFold.encodeList
      ((List.finRange (q x).length).map (tag x))))
    (hj : Fast w (fun x => (j x).word))
    (mem : ∀ x, q x ∈ systems (j x).d.packet m (j x).s (j x).i)
    {r : Ref q → Row} (p : Line (rowWord w tag) r)
    (eq : ∀ x : Ref q, project (r x) = (q x.1).get x.2) :
    Rows w q tag (fun x => Budget.roots (j x).d.packet) := by
  have t : Job.Member (fun x : Ref q => j x.1) m (fun x => (q x.1).get x.2) :=
    fun x => ⟨_,mem x.1,List.get_mem ..⟩
  have a := hj.via Sigma.fst (first (Fast.self (rowWord w tag)))
  refine ⟨gen,Job.small t,Job.gates t,?_,?_,?_,?_,?_⟩
  · simp only [← eq]; exact p.strict
  · simp only [← eq]; exact p.gates.len
  · intro k _
    simp only [← eq]
    exact p.gates.kind (Len.const k)
  · intro i hi
    apply Job.value a t i hi
    simp only [← eq]
    exact p.form.a₄.localK i hi
  intro k _ i hi
  apply Job.gate a t k i hi
  simp only [← eq]
  exact (p.gates.poly (Len.const k)).localK i hi

theorem bundle {s : X → List Row} (hj : Fast w (fun x => (j x).word))
    (mem : ∀ x, s x ∈ raw (j x).d.packet m (j x).s (j x).i)
    (sheet : Sheets w s) :
    Rows w (fun x => block (s x)) (labels _) (fun x => Budget.roots (j x).d.packet) := by
  let q x := block (s x)
  let n x := (q x).length
  have size : Len w n :=
    (sheet id (Fast.self w)).reduce.len.change (fun _ => by simp [n,q,block])
  have lines := (sheet Sigma.fst (outer w n)).reduce
  obtain ⟨a,p,h⟩ := lines.get (idx w n)
  have src (x : X) : q x ∈ systems (j x).d.packet m (j x).s (j x).i :=
    List.mem_map.mpr ⟨_,mem x,rfl⟩
  apply rows_of_line (tag:=labels q) (Compact.Emit.run size (idx w n)) hj src p
  intro x
  have e := x.2.isLt
  simp only [q,block,List.length_map] at e
  rw [h x e]
  simp only [q,block,List.get_eq_getElem,List.getElem_map]

end
end Bloom.Search.RealSpace.Radical.Layer
