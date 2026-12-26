import Blooming.PanelSkyRows
import Blooming.PanelLand
import Blooming.CornerLegacy

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
open Realize.Skyline

theorem Past.Limits.flight (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    Realize.Fan ℱ (fun i => (X i).specimen) v := by
  have r := h.legacy box
  have s := Sample.strip (X:=X) (ℱ:=ℱ)
  exact r.fan box (Sample.ends box h.align r.corners h.time h.taper)
    ((Realize.interface_limit box h.align.height h.align.depth h.align.radial h.cot h.taper).congr'
      (Eventually.of_forall (fun i => (X i).split.symm))) (s.child box h.align.height)
    (s.tail box r.corners h.time)

def OutsideCheck {n : Nat} {d : Solid (n+16)} (mode : Bool) (j : Option Trace.Flag) (T : Plan.Table d) (s : Fin (n+16) → Time) (g : Face n) :=
    ∃ w : V, ∃ k l : ℝ, k < l ∧ VertexBound T s g w k ∧
    ∀ f : Face n, Panel.Strip.member (number f) → number f ≠ base n → (closeBy mode j = true → f ≠ W) → VertexBound T s f (-w) (-l)

theorem OutsideCheck.miss {n : Nat} {d : Solid (n+16)} {s : Fin (n+16) → Time} {mode : Bool} {j : Option Trace.Flag} {T : Plan.Table d} {g : Face n} (h : OutsideCheck mode j T s g) (p q : d.Point)
    (m : Panel.Strip.member p.face) (off : p.face ≠ base n) (eq : number g = q.face)
    (unlessWall : closeBy mode j = true → p.face ≠ number W) :
    ¬ d.motion.Touch s p q := by
  obtain ⟨w,k,l,e,a,b⟩ := h
  have c := b (face p.face) (by simpa) (by simpa)
    (fun a b => unlessWall a (by rw [← b,number_face]))
  have r := c.all (x:=p.p) (by rw [number_face]; exact p.mem)
  have t := a.all (x:=q.p) (by rw [eq]; exact q.mem)
  intro z
  change Panel.place d s p.face p.p = Panel.place d s q.face q.p at z
  rw [number_face,z,show ∀ y, dot (-w) y = -dot w y by intro y;simp [dot];ring] at r
  rw [eq] at t
  exact e.not_ge ((neg_le_neg_iff.mp r).trans t)

theorem lit_subset {n : Nat} {g : Face n} {k : Nat} (m : loose g)
    (hk : k ∈ light) (c : g ∈ corners (core n ⟨k%30,Nat.mod_lt _ (by decide)⟩))
    {mode : Bool} {j : Option Flag} (w : closeBy mode j = true → g ≠ W) :
    k ∈ lit mode j := by
  rw [lit]
  split
  next b =>
    obtain h|⟨i,rfl⟩ := m
    · exact (w b h).elim
    simp only [light,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> first | decide | simp [core,Pattern.fixed,corners,W,panel] at c
  exact hk

theorem Past.Limits.opposed {mode : Bool} (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {j : Option Flag} (u : j ∈ beyond) :
    ∀ᶠ i in ℱ, SixSmall (X i).specimen.table → ∀ s, Realize.Shows (X i).specimen (z mode) s →
      OutsideCheck mode j (X i).specimen.table s (j.map Sum.inl) := by
  have f := h.flight box
  have out : ∀ᶠ i in ℱ, SixSmall (X i).specimen.table → SafeOut mode j (X i).specimen := by
    by_cases t : j ∈ nearList
    · exact (short_list box f).mono fun _ w b => near_ok (w b) u t
    exact (regular_ok (mode:=mode) box f u t).mono fun _ r _ => r
  let a : TestPath mode := ⟨Realize.Skyline.step mode,rfl⟩
  filter_upwards [out,Realize.Skyline.points a f box u,Realize.Skyline.edges a f h.align box u] with i e p b small s q
  refine ⟨(choose mode j).dir,(choose mode j).cut,(choose mode j).cut + (1:ℝ),
    lt_add_one _,e small s q,?_⟩
  intro g m off w y r c
  rcases panel_corners r (mem_loose m off) c with ⟨k,hk,rfl⟩|⟨k,t⟩
  · exact p k (lit_subset (mem_loose m off) hk c w) s q _ m
  exact over_rows (X i) s _ _ _ (fun x a y d z l => b x a y d z l s q _ m) t

theorem Past.Limits.sky (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, SixSmall (X i).specimen.table → (∃ a : Panel.Strip (X i).specimen.body, a.OpenSide) →
      Route.Sky (Compact.Emit.register (X i).input) Route.release (X i).specimen.body := by
  have a : ∀ᶠ i in ℱ, ∀ j ∈ beyond, SixSmall (X i).specimen.table → ∀ s, Realize.Shows (X i).specimen (z true) s →
      OutsideCheck true j (X i).specimen.table s (j.map Sum.inl) :=
    members beyond _ (fun _ g => h.opposed box g)
  filter_upwards [a] with i u sm b s e
  obtain ⟨_,w⟩ := b
  have r : Realize.Shows (X i).specimen (z true) s := by
    intro j
    exact (congrArg Subtype.val (e j)).trans (by simp only [z,ite_true];split <;> rfl)
  apply w.rest (e .Q) (e .T)
  intro p q m off ext n
  obtain ⟨j,g,k⟩ := outside_kind ext n
  exact (u j g sm s r).miss p q m off k (by simp [closeBy])

end
end Bloom.Plan.MeshCert
