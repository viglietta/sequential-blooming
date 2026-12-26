import Blooming.PanelUpper

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
open Cert.Ref
open Compact.Emit (register)

namespace Contact
variable {x : Sample} {s : Fin (x.specimen.n+16) → Time}

theorem margin {ι : Type} (l : List ι) (P : ι → Prop) (f : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ l, P i → f i < b) : ∃ k, k < b ∧ ∀ i ∈ l, P i → f i ≤ k := by
  induction l with
  | nil => exact ⟨b-1,by linarith,by simp⟩
  | cons i l ih =>
    obtain ⟨k,w,r⟩ := ih (fun j u => h j (List.mem_cons_of_mem _ u))
    by_cases q : P i
    · refine ⟨max k (f i),max_lt w (h i List.mem_cons_self q),?_⟩
      intro j t a
      rcases List.mem_cons.mp t with rfl|u
      · exact le_max_right ..
      exact (r _ u a).trans (le_max_left ..)
    exact ⟨k,w,by
      intro j t a
      rcases List.mem_cons.mp t with rfl|u
      · exact (q a).elim
      exact r j u a⟩

def Along (f : V → ℝ) := ∃ w : V, ∃ b : ℝ, ∀ y, f y = dot w y + b

theorem strict {n : Nat} {d : Solid (n+16)} {z : Fin (n+16) → Time}
    {T : Plan.Table d} {i : Pattern.Face n} {f : V → ℝ} (lf : Along f)
    (h : ∀ y ∈ vertices n, i ∈ corners y →
      f (Spatial.Panel.place d z (number i) (T.atPoint y)) < 0) {p : V}
    (m : d.onFace (number i) p) : f (Spatial.Panel.place d z (number i) p) < 0 := by
  obtain ⟨w,b,r⟩ := lf
  simp only [r,←lt_sub_iff_add_lt] at h ⊢
  obtain ⟨k,hk,y⟩ := margin (vertices n) (fun x => i ∈ corners x)
    (fun x => dot w (Spatial.Panel.place d z (number i) (T.atPoint x))) (0-b) h
  exact lt_of_le_of_lt (VertexBound.all (T:=T) (s:=z) (w:=w) y m) hk

def edgeScore (v : PhysicalTest.Point) (C : ℝ) (p : V) := PanelB.g v p + C * PanelB.q v p

theorem along_score (v : PhysicalTest.Point) (C : ℝ) : Along (edgeScore v C) := by
  let w := PanelB.P v Tangent.L - PanelB.E v Tangent.m • PanelB.P v Cert.Ref.F +
    C • PanelB.P v Tangent.Y
  refine ⟨w,-(dot (PanelB.P v Tangent.L) (PanelB.P v Tangent.baseB) -
    PanelB.E v Tangent.m * dot (PanelB.P v Cert.Ref.F) (PanelB.P v Tangent.baseB)), fun p => ?_⟩
  simp only [edgeScore,PanelB.g,PanelB.q,w]
  simp [dot]
  ring

def stopFoot (x : Sample) (s : Fin (x.specimen.n+16) → Time) (k : Nat) :=
  Spatial.Panel.place x.specimen.body s (number W) (x.specimen.node k)

def highOK (x : Sample) (s : Fin (x.specimen.n+16) → Time) (v : PhysicalTest.Point) (C : ℝ) :=
  ∀ y ∈ vertices x.specimen.n, W ∈ corners y →
    edgeScore v C (Spatial.Panel.place x.specimen.body s (number W) (x.specimen.table.atPoint y)) < 0

theorem high_safe {C : ℝ} (h : highOK x s v C)
    (op : s (high x) = Spatial.time.finish)
    (p q : x.specimen.body.Point) (w : p.face = number W) (u : q.face = headB x) :
    ¬ x.specimen.body.motion.Touch s p q := by
  have f := strict (T:=x.specimen.table) (z:=s) (i:=W) (p:=p.p) (along_score v C) h
    (by rw [←w]; exact p.mem)
  obtain ⟨g,b⟩ := deployedB (v:=v) (p:=q.p) (by rw [← u]; exact q.mem) op
  intro r
  change Spatial.Panel.place _ _ p.face p.p = Spatial.Panel.place _ _ q.face q.p at r
  rw [←w,r,u,edgeScore,b,mul_zero,add_zero] at f
  exact f.not_ge g

end Contact

end
end Bloom.Plan.MeshCert
