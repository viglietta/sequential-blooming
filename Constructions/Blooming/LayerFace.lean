import Blooming.LayerBundle
import Blooming.LayerEdge

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → Job} {f g : ∀ x, Face (j x).n} {m : Mode}

def joined (j : Job) (m : Mode) (f g : Face j.n) (z : List Row) :=
  side j m f ++ side j m g ++ z

def violates (s : List Row) := (Sentence.combine (block s)).succeeds = true

def bad (j : Job) (m : Mode) (f g : Face j.n) :=
  ∃ z ∈ distinction j.d.packet m j.s j.i f g, violates (joined j m f g z)

def extra (a : Form) (b : Bool) := [plain true (if b then a else (Form.of .z).sub a)]

def component (u : Forms) (i : Fin 3) : Form := [u.x,u.y,u.z][i.val]'i.isLt

def offsetTest (j : Job) (f g : Face j.n) (i : Fin 3 × Bool) :=
  extra (component (delta (earlier j.d.packet j.s j.i f)
    (earlier j.d.packet j.s j.i g)) i.1) i.2

theorem six (a : Forms) (z : List Row) :
    z ∈ differs a ↔ ∃ i : Fin 3 × Bool, z = extra (component a i.1) i.2 := by
  simp [differs,signed,Prod.exists,Fin.exists_fin_succ,extra,component]
  tauto

theorem joined_ok (m : Mode) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f)
    (hg : Idx w g) {a : X → List Row} (h : Sheets w a) :
    Sheets w (fun x => joined (j x) m (f x) (g x) (a x)) := by
  intro Y v e he
  exact ((panel m (hj.via e he) (hf.via e he)).append
    (panel m (hj.via e he) (hg.via e he))).append (h e he)

theorem offset_ok (i : Fin 3 × Bool) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f)
    (hg : Idx w g) : Sheets w (fun x => offsetTest (j x) (f x) (g x) i) := by
  intro Y v e he
  have l := (readPathOK (hj.via e he) (hf.via e he)).push
  have r := (readPathOK (hj.via e he) (hg.via e he)).push
  have d := deltaOK l r
  have c : Aff v blank (fun y => component (delta
      (earlier (j (e y)).d.packet (j (e y)).s (j (e y)).i (f (e y)))
      (earlier (j (e y)).d.packet (j (e y)).s (j (e y)).i (g (e y)))) i.1) := by
    generalize i.1 = k
    fin_cases k
    · exact d.x
    · exact d.y
    · exact d.z
  unfold offsetTest extra
  apply TableOK.one
  apply Line.plainOK (Bit.const true)
  cases i.2
  · exact (Aff.of (.fixed 0)).minus c
  · exact c

end
end Bloom.Search.RealSpace.Radical.Layer
