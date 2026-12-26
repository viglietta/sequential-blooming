import Blooming.EmitPlaneBound

namespace Bloom.Plan.EmitPlane.Correct
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
open Reference (RPoint cast Accurate range start round round_error start_center
  pad packet width round_size write read)
noncomputable section

variable {I : Type} {w : I → Word} {p : I → ℕ} {a : I → RPoint} {s : I → Settings}

theorem next_fast (q : ∀ i, Q w (fun x => s x i)) (t : Len w p)
    (h : ∀ i, Q w (fun x => a x i)) (i : Param) :
    Q w (fun x => next (s x) (p x) (a x) i) := by
  have j : ∀ i, Q w (fun x => rational (s x) (a x) i) := by
    rintro (k|k)
    · exact h k
    exact q k
  have z := approx_fast (a:=fun x => rational (s x) (a x)) t j (step i)
  exact (z.mul z).root t

private theorem trim_program {A : Type} {s t : A → Word} (u : Fast s t) :
    ∃ g, Shrink g ∧ ∀ a, g (s a) = (t a).take (s a).length := by
  obtain ⟨g,time,spec⟩ := u
  refine ⟨fun v => (g v).take v.length,⟨?_,fun v => by simp⟩,fun a => ?_⟩
  · have j := Fast.self (fun x : Word => x)
    exact ((j.call time).take j.len).done
  exact congrArg (List.take (s a).length) (spec a)

theorem transition (q : ∀ i, Q w (fun x => s x i)) :
    ∃ g, Shrink g ∧ ∀ x m a, g (pairWords (w x) (pad m a)) =
      (pairWords (w x) (pad m (next (s x) m a))).take (pairWords (w x) (pad m a)).length := by
  let key (j : I × ℕ × RPoint) := pairWords (w j.1) (pad j.2.1 j.2.2)
  have l : Fast key (fun j => w j.1) :=
    ((Fast.self key).call firstWord_polyTime).change fun _ => firstWord_pair _ _
  have r : Fast key (fun j => pad j.2.1 j.2.2) :=
    ((Fast.self key).call secondWord_polyTime).change fun _ => secondWord_pair _ _
  obtain ⟨t,h⟩ := read (w:=key) (p:=fun j => j.2.1) (a:=fun j => j.2.2) r
  have u : Fast key (fun j => pad j.2.1 (next (s j.1) j.2.1 j.2.2)) :=
    write (w:=key) (p:=fun j => j.2.1) (a:=fun j => next (s j.1) j.2.1 j.2.2) t
      (next_fast (w:=key) (p:=fun j => j.2.1) (a:=fun j => j.2.2) (s:=fun j => s j.1)
        (fun i => (q i).via Prod.fst l) t h)
  obtain ⟨g,sh,e⟩ := trim_program (l.pair u)
  exact ⟨g,sh,fun x m a => e (x,m,a)⟩

open SectionF.RegisteredIteration (iter iter_succ_outer)

theorem iter_fast {d : ℕ} (r : AccurateStep d)
    (q : ∀ i, Q w (fun x => s x i)) (h : ∀ x, Admissible (s x)) (t : Len w p) :
    Fast w (fun x => pad (p x+d) (iterate (s x) (p x+d) (p x+1))) := by
  obtain ⟨g,sh,e⟩ := transition (s:=s) q
  have j (x : I) (m k : ℕ) : iter g k (pairWords (w x) (pad (m+d) start)) =
      pairWords (w x) (pad (m+d) (iterate (s x) (m+d) k)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter_succ_outer,ih,e,iterate]
      apply List.take_of_length_le
      change (pairWords _ (pad _ (iterate (s x) (m+d) (k+1)))).length ≤ _
      rw [pairWords_length,pairWords_length,pad_size r (h x),pad_size r (h x)]
  have a := write (a:=fun _ => start) (t.add (Len.const d)) (fun _ => Q.const _)
  have u := ((Fast.self w).pair a).iter sh (t.add (Len.const 1))
  exact (u.call secondWord_polyTime).change fun x =>
    (congrArg secondWord (j x (p x) (p x+1))).trans (secondWord_pair _ _)

def solution (s : Settings) (m : ℕ) := iterate s (m+Classical.choose rate) (m+1)

theorem solution_fast (q : ∀ i, Q w (fun x => s x i)) (h : ∀ x, Admissible (s x))
    (t : Len w p) (i : Param) : Q w (fun x => solution (s x) (p x) i) :=
  (read (p:=fun x => p x + Classical.choose rate) (a:=fun x => solution (s x) (p x))
    (iter_fast (s:=s) (Classical.choose_spec rate) q h t)).2 i

theorem solution_inside {s : Settings} (h : Admissible s) (m : ℕ) :
    cast (solution s m) ∈ region :=
  inside (Classical.choose_spec rate) h m (m+1)

local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

theorem solution_error {s : Settings} (h : Admissible s) (m : ℕ) {a : Point}
    (ha : a ∈ region) (z : readings s a = 0) :
    dist (cast (solution s m)) a ≤ rad * dyadic m :=
  accuracy (Classical.choose_spec rate) h m ha (by rw [update_eq,adjust_iff,z])

theorem residual {s : Settings} (h : Admissible s) (m : ℕ) :
    ‖readings s (cast (solution s m))‖ ≤ dyadic m := by
  obtain ⟨a,⟨ha,z⟩,_⟩ := solve_real h
  let x := cast (solution s m)
  have p := (change h).half (solution_inside h m) ha
  have e : update s a = a := by rw [update_eq,adjust_iff,z]
  rw [e] at p
  have q : dist x (update s x) = ‖mix (readings s x)‖ := by
    rw [dist_eq_norm,update_eq,adjust,sub_sub_cancel]
  have r : dist x a ≤ rad * dyadic m := solution_error h m ha z
  have v : rad ≤ 1/3000 := by norm_num [rad,grid]
  change dist (update s x) a ≤ dist x a/2 at p
  apply (mix_large _).trans
  rw [← q]
  linarith only [dist_triangle_right x (update s x) a,p,r,
    mul_le_mul_of_nonneg_right v (dyadic_pos m).le]

end
end Bloom.Plan.EmitPlane.Correct
