import Blooming.RealSpaceLogic
import Blooming.RealSpaceCount
import Blooming.RealSpaceSample

namespace Bloom.Search.RealSpace
open Spatial Polynomial
noncomputable section
namespace Formula

def clocked (u : Formula) := conj (conj (neg (pos (-X))) (neg (pos (X-1)))) u

theorem clocked_ok (u : Formula) (t : ℝ) :
    u.clocked.run t ↔ t ∈ Set.Icc (0:ℝ) 1 ∧ u.run t := by
  simp [clocked,run,Set.mem_Icc]

def list (u : Formula) : List ℝ[X] := X :: (X-1) :: u.factors

theorem list_ne (u : Formula) : ∀ p ∈ u.list, p ≠ 0 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|k
  · exact X_ne_zero
  rcases List.mem_cons.mp k with rfl|h
  · simpa using X_sub_C_ne_zero (1:ℝ)
  exact factors_ne _ _ h

theorem list_degree (u : Formula) (h : u.Small) : ∀ p ∈ u.list, p.natDegree ≤ 16 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|k
  · simp
  rcases List.mem_cons.mp k with rfl|w
  · exact (natDegree_sub_le ..).trans (by simp)
  exact h _ w

def succeeds (u : Formula) : Bool :=
  u.list.any fun p => u.list.any fun q =>
    decide (0 < count u.clocked (rootProbe p q))

theorem succeeds_iff (u : Formula) :
    u.succeeds = true ↔ ∃ t : Time, u.run t.val := by
  have st (a b : ℝ) (nz : ∀ z ∈ Set.Ioo a b, ∀ p ∈ u.list, p.eval z ≠ 0) :=
    u.stable a b (fun z hz p hp => nz z hz p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
  simp only [succeeds,List.any_eq_true,decide_eq_true_eq,count_pos,clocked_ok]
  rw [← sample_iff u.list u.run u.list_ne (by simp [list]) (by simp [list]) st]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,h⟩
  rintro ⟨t,h⟩
  exact ⟨t.val,t.property,h⟩

theorem apply_congr (u : Formula) {p : ℝ[X]} (hp : p ≠ 0) (k : p.natDegree ≤ 63)
    (H J : ℝ[X] → ℤ) (e : ∀ q : ℝ[X], q.natDegree ≤ 63 → H q = J q) :
    ∀ q : ℝ[X], q.natDegree ≤ 63 → u.applyTo p H q = u.applyTo p J q := by
  have m (v : ℝ[X]) : (v % p).natDegree ≤ 63 :=
    le_trans (natDegree_le_of_degree_le
      ((degree_mod_lt v hp).le.trans degree_le_natDegree)) k
  induction u generalizing H J with
  | pos u => exact fun q _ => congrArg₂ (· + ·) (e _ (m (u*q))) (e _ (m (u*u*q)))
  | conj a b l r => exact r _ _ (l _ _ e)
  | neg a l =>
    intro q h
    rw [applyTo,applyTo,l H J e q h,e q h]

end Formula

def solve {n : Nat} (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :=
  (systems r m s i).any fun q => (Formula.combine q).succeeds

variable {n : Nat} {r : Packet n} {D : Solid n}

theorem bounded (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n)
    (q : List Test) (hq : q ∈ systems r m s i)
    {p u : ℝ[X]} (hp : p ∈ (Formula.combine q).list) (hu : u ∈ (Formula.combine q).list) :
    let h := rootProbe p u
    h ≠ 0 ∧ h.natDegree ≤ 63 ∧
    ∀ J : ℝ[X] → ℤ, (∀ z : ℝ[X], z.natDegree ≤ 63 → Formula.query h z = J z) →
      (Formula.combine q).clocked.count h = (Formula.combine q).clocked.applyTo h J 1 := by
  let a := Formula.combine q
  have nz := probe_ne (a.list_ne p hp) (a.list_ne u hu)
  have b := a.list_degree (Formula.small_combine ((bounds r m s i).2 q hq).2)
  have d := probe_deg (b p hp) (b u hu)
  exact ⟨nz,d,fun J e => Formula.apply_congr _ nz d _ J e 1 (by simp)⟩

theorem solve_iff (rep : Represents r D) (m : Mode) (s : Pose n) (i : Fin n) :
    solve r m s i = true ↔ ¬ legal D m s i := by
  rw [illegal_iff rep]
  simp only [solve,List.any_eq_true,Formula.succeeds_iff,Formula.combine_ok,Sat]

theorem strict (rep : Represents r D) (s : Pose n) (i : Fin n) :
    solve r .strict s i = false ↔ D.motion.Strict s i := by
  rw [← Bool.not_eq_true,solve_iff rep,not_not]
  rfl

theorem weak (rep : Represents r D) (s : Pose n) (i : Fin n) :
    solve r .weak s i = false ↔ D.motion.Weak s i := by
  rw [← Bool.not_eq_true,solve_iff rep,not_not]
  rfl

end
end Bloom.Search.RealSpace
