import Blooming.PhysicalTestTransfer
import Blooming.Reading

namespace Bloom.PhysicalTest
noncomputable section
open Spatial Reading
variable {m : ℕ} {A : Type} [DecidableEq A] {t : Logic.Test m A}
variable {v : Point} {τ ε : ℝ}
variable {d : Solid (Logic.N t + 16)} {x y : Positions t} {i : Trace.Flag}

def OrderCover (v : Point) (τ ε : ℝ) (t : Logic.Test m A)
    (d : Solid (Logic.N t + 16)) : Prop :=
  ∀ (x : Positions t) (i : Trace.Flag) (r : Cert.Ref.Test), r ∈ Cert.Ref.tests →
    r.applies (Setting t x) i = true →
    Witness d x (Pattern.flag t i) ε (patch (testRow v r) τ)

theorem rows (rad : Radius v τ ε) (input : d.Input) (g : OrderCover v τ ε t d)
    (arc : Motion.Arc d.motion.Weak x y) : Trace.Permitted (Setting t x) (Setting t y) := by
  obtain ⟨j,rfl,safe⟩ := arc
  rcases Pattern.cover t j with ⟨h,rfl⟩|⟨s,rfl⟩
  · refine .inr ⟨h,?_,by simp only [Setting,Pattern.step_flag]⟩
    cases b : Trace.blocked (Setting t x) h with
    | false => rfl
    | true =>
      rw [Cert.Ref.table,List.any_eq_true] at b
      obtain ⟨r,m,e⟩ := b
      exact False.elim (rad.order input m (g x h r m e) safe)
  · exact .inl (Pattern.step_slot t x s).1.symm

theorem opened (arc : Motion.Arc d.motion.Weak x y)
    (op : Trace.Opens (Setting t x) (Setting t y) i) :
    d.motion.Weak x (Pattern.flag t i) := by
  obtain ⟨j,rfl,safe⟩ := arc
  by_cases h : Pattern.flag t i = j
  · exact h.symm ▸ safe
  · have p := op.1
    have q := op.2
    simp only [Setting,Pattern.read_flag,toggle,ite_eq_right h] at p q
    exact False.elim (Bool.false_ne_true (p.symm.trans q))

theorem available (rad : Radius v τ ε) (input : d.Input) (g : OrderCover v τ ε t d)
    (arc : Motion.Arc d.motion.Weak x y) (op : Trace.Opens (Setting t x) (Setting t y) i) :
    Trace.blocked (Setting t x) i = false :=
  (Trace.single (rows rad input g arc) (h:=i) (by rw [op.1,op.2];decide)).1

end
end Bloom.PhysicalTest
