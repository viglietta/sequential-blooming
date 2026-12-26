import Blooming.PhysicalTest
import Blooming.CornerInput
import Blooming.PanelLink

namespace Bloom.Realize
noncomputable section
open Spatial PhysicalTest Filter Topology

def asPoint (p : V) : R3 := ⟨p.1,p.2.1,p.2.2⟩

def shift (o : V) (p : R3) := asPoint (vec p - o)

@[simp] theorem shift_vec (o : V) (p : R3) : vec (shift o p) = vec p - o := rfl

def centered (o : V) (r : Cert.Row ℝ) := replace r (shift o r.x) (shift o r.y) (shift o)

theorem centered_positive (o : V) {r : Cert.Row ℝ} (hit : r.Transverse) :
    (centered o r).Transverse := by
  have D (x y : R3) : shift o x - shift o y = x-y := by
    change asPoint ((vec x-o)-(vec y-o)) = _
    rw [sub_sub_sub_cancel_right]
    rfl
  have a : (centered o r).N = r.N := by
    simp only [centered,replace,Cert.Row.N,D]
  have b : (centered o r).u = r.u := by
    rw [Cert.Row.u,a];exact congrArg (Cert.V.dot r.N) (D r.p r.y)
  have c : (centered o r).v = r.v := by
    rw [Cert.Row.v,a];exact congrArg (Cert.V.dot r.N) (D r.x r.p)
  obtain ⟨l,u,g⟩ := (signs r).mp hit
  refine (signs _).mpr ⟨b.symm ▸ l,c.symm ▸ u,?_⟩
  intro e m
  rw [centered,replace_edges] at m
  obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp m
  have p : 0 < r.inside x y := g (x,y) h
  change 0 < (centered o r).inside (shift o x) (shift o y)
  rw [Cert.Row.inside,a,D,Cert.Row.numerator,b,c]
  simp only [centered,replace,D]
  exact p

theorem members {α : Type} {β : Type} {ℱ : Filter α} (l : List β)
    (P : β → α → Prop) (h : ∀ b ∈ l, ∀ᶠ i in ℱ, P b i) :
    ∀ᶠ i in ℱ, ∀ b ∈ l, P b i := by
  induction l with
  | nil => exact Eventually.of_forall (by simp)
  | cons x xs ih =>
    filter_upwards [h x List.mem_cons_self,ih (fun y m => h y (List.mem_cons_of_mem _ m))]
      with i p q y m
    rcases List.mem_cons.mp m with rfl|a
    · exact p
    · exact q y a

structure Data where
  n : Nat
  body : Solid (n+16)
  table : Plan.Table body

namespace Data
variable (D : Data)
def index (i : Trace.Flag) := Pattern.idx (n:=D.n) (.inl i)
def face (i : Trace.Flag) := (D.index i).succ
def node (k : Nat) := D.table.atPoint (Pattern.core D.n ⟨k%30, Nat.mod_lt _ (by decide)⟩)
end Data

variable {α : Type} {ℱ : Filter α} {F : α → Data}

def Approaches (ℱ : Filter α) (F : α → Data) (s : ∀ i, Fin ((F i).n+16) → Time)
    (src : Trace.Flag) (v : R3) := ∀ e : ℝ, 0 < e → ∀ᶠ i in ℱ,
      Close (F i).body (s i) ((F i).face src) e v

theorem obstruction {s : ∀ i, Fin ((F i).n+16) → Time}
    {src dst : Trace.Flag} (ne : src ≠ dst) {r : Cert.Row ℝ} (hit : r.Transverse)
    (x : Approaches ℱ F s src r.x) (y : Approaches ℱ F s src r.y)
    (target : ∀ p ∈ vertices r, Approaches ℱ F s dst p) :
    ∀ᶠ i in ℱ, ¬ (F i).body.motion.Clear (s i) := by
  obtain ⟨e,pos,u⟩ := stable hit
  have all := members (vertices r)
    (fun p i => Close (F i).body (s i) ((F i).face dst) e p)
    (fun p m => target p m e pos)
  filter_upwards [x e pos,y e pos,all] with i f g h
  have sep : (F i).face src ≠ (F i).face dst := by simp [Data.face,Data.index,ne]
  obtain ⟨p,v,w⟩ := assemble ⟨sep,f,g,h⟩
  exact collision (F i).table.input v (u p w)

end
end Bloom.Realize
