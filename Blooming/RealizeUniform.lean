import Blooming.RealizeMeets

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

def Stops (D : Data) (σ : Settings) (i : Flag) :=
  ∃ t : Time, Block D (pulse σ i t.val)

theorem Stops.denied {D : Data} {x : Bloom.Pose (D.n+16)} {i : Flag}
    (a : Stops D (D.setting x) i) : ¬ D.body.motion.Weak x (D.index i) := by
  obtain ⟨t,b⟩ := a
  exact fun p => b _ (fun j => signal D x i j t) (p _)

structure Narrow (D : Data) (σ : Settings) : Prop where
  high : σ .P = false → σ .C = false → σ .V = true → Stops D σ .B
  barrier : Trace.Prep σ → Stops D σ .V
  low : Trace.Prep σ → σ .Q = false → Stops D σ .C ∧ Stops D σ .P

structure Uniform (D : Data) : Prop where
  order : Order D
  fan : ∀ σ, Narrow D σ

namespace Fan
variable (h : Fan ℱ F v) (box : Cert.Brackets bounds v)
include h box

theorem arrests {σ : Settings} {j : Flag} {k : Fin 5} {a : ℝ}
    (l : 0 ≤ a ∧ a ≤ 1) (m : Meets v k (pulse σ j a)) :
    ∀ᶠ i in ℱ, Stops (F i) σ j :=
  (h.blocks box m).mono fun _ u => ⟨⟨a,l⟩,u⟩

theorem narrow (σ : Settings) : ∀ᶠ i in ℱ, Narrow (F i) σ := by
  have a : ∀ᶠ i in ℱ, σ .P = false → σ .C = false → σ .V = true → Stops (F i) σ .B := by
    by_cases e : σ .P = false ∧ σ .C = false ∧ σ .V = true
    · obtain ⟨p,c,u⟩ := e
      obtain ⟨d,f⟩ := high box p c u
      cases q : σ .Q
      · exact (h.arrests box (by norm_num) (d q)).mono fun _ b _ _ _ => b
      · exact (h.arrests box (by norm_num) (f q)).mono fun _ b _ _ _ => b
    exact Eventually.of_forall fun _ p c u => False.elim (e ⟨p,c,u⟩)
  by_cases p : Trace.Prep σ
  · obtain ⟨t,m⟩ := barrier box p
    have b := h.arrests box t.property m
    cases q : σ .Q
    · obtain ⟨c,g⟩ := low v p q
      filter_upwards [a,b,h.arrests box (by norm_num) c,h.arrests box (by norm_num) g]
        with i g1 g2 g3 g4
      exact ⟨g1,fun _ => g2,fun _ _ => ⟨g3,g4⟩⟩
    · filter_upwards [a,b] with i g1 g2
      exact ⟨g1,fun _ => g2,fun _ z => False.elim (Bool.false_ne_true (z.symm.trans q))⟩
  exact a.mono fun _ u => ⟨u,fun e => False.elim (p e),fun e => False.elim (p e)⟩

local instance : Fintype Flag := Fintype.ofList flags (by intro i;cases i <;> decide)

theorem uniform : ∀ᶠ i in ℱ, Uniform (F i) := by
  have q : ∀ᶠ i in ℱ, ∀ σ, Narrow (F i) σ := eventually_all.mpr (h.narrow box)
  filter_upwards [h.fixed.order box,q] with i u l
  exact ⟨u,l⟩

end Fan
end
end Bloom.Realize
