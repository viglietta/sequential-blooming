import Blooming.BitMachineValid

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

theorem Known.bounded {f : X → Nat} {n : Nat} (m : ∀ x, f x ≤ n)
    (h : Len w f) : Known w f := by
  have aux (k : Nat) : Known w (fun x => min (f x) k) := by
    induction k with
    | zero => simpa using (Known.const (w:=w) (0:Nat))
    | succ k ih =>
      have e : Can w (fun x => f x ≤ k) := by
        have p := h.take (Len.const k)
        refine (Can.bit (p.eq h)).change ?_
        intro x
        rw [decide_eq_true_eq]
        exact ⟨fun u => by
          have z := congrArg List.length u
          simp [SectionI.Reg.rep] at z
          omega,fun u => List.take_of_length_le (by simp [SectionI.Reg.rep,u])⟩
      apply (Known.branch e ih (Known.const (k+1))).change
      intro x
      split <;> omega
  exact (aux n).change (fun x => min_eq_left (m x))

theorem Known.check {f : X → Check} (h : Fast w (fun x => checkCode (f x))) : Known w f := by
  have zero := Can.bit (h.eq (Fast.const []))
  have neg := Can.bit (h.eq (Fast.const [false]))
  apply (Known.branch zero (Known.const Check.zero)
    (Known.branch neg (Known.const Check.neg) (Known.const Check.pos))).change
  intro x
  cases f x <;> rfl

theorem Valid.pick {f : X → A} (h : Known w f) (g : X → A → Formula)
    (k : ∀ a, Valid w l (fun x => g x a)) : Valid w l (fun x => g x (f x)) := by
  unfold Known at h
  induction h with
  | leaf e => obtain ⟨a,rfl⟩ := e;exact k a
  | branch c _ _ a b =>
    apply (Valid.branch c a b).change
    intro x
    dsimp only
    split <;> rfl

theorem Valid.all {f : X → A → Formula} (d : Dictionary w l) (as : List A)
    (ok : ∀ a ∈ as, Valid w l (fun x => f x a)) :
    Valid w l (fun x => Formula.all (as.map (f x))) := by
  induction as with
  | nil => exact .pos (Poly.one d)
  | cons a as ih =>
    exact .conj (ok a List.mem_cons_self) (ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)))

theorem gate_list (u : Test) (e : u.gate.length ≤ 14) :
    (List.range (min u.gate.length 14)).map (condAt u) = u.gate := by
  rw [min_eq_left e]
  apply List.ext_getElem
  · simp
  intro i hi he
  simp [condAt,List.getElem?_eq_getElem he]

structure Data (w : X → Word) (l : X → List ℚ) (u : X → Test) : Prop where
  small : ∀ x, (u x).small
  gates : ∀ x, (u x).gate.length ≤ 14
  strict : Known w (fun x => (u x).strict)
  length : Known w (fun x => (u x).gate.length)
  check : ∀ j : Nat, j < 14 → Known w (fun x => (condAt (u x) j).1)
  value : Poly w l (fun x => (u x).value.poly)
  gate : ∀ j : Nat, j < 14 → Poly w l (fun x => (condAt (u x) j).2.poly)

theorem cond_small (u : Test) (h : u.small) (j : Nat) : (condAt u j).2.deg ≤ 16 := by
  by_cases e : j < u.gate.length
  · rw [condAt,List.getElem?_eq_getElem e]
    exact h.2 _ (List.getElem_mem e)
  rw [condAt,List.getElem?_eq_none (le_of_not_gt e)]
  exact (by decide : (0:Nat) ≤ 16)

theorem Rows.select {q : X → List Test} {tag : RowTag q} (a : Rows w q tag l)
    (f : Y → Ref q) (h : Fast v (fun y => rowWord w tag (f y))) :
    Data v (fun y => l (f y).1) (fun y => (q (f y).1).get (f y).2) := by
  have d := ((a.value 0 (by decide)).via f h).dict
  exact ⟨fun y => a.small _,fun y => a.gates _,
    Known.bool (Can.bit (Fast.via a.strict f h)),
    Known.bounded (fun _ => a.gates _) (Fast.via a.length f h),
    fun j e => Known.check ((a.check j e).via f h),
    Poly.ofInput d (fun y => (a.small (f y)).1) (fun i e => (a.value i e).via f h),
    fun j e => Poly.ofInput d (fun y => cond_small _ (a.small (f y)) j)
      (fun i z => (a.gate j e i z).via f h)⟩

theorem Data.valid {u : X → Test} (a : Data w l u) (d : Dictionary w l) :
    Valid w l (fun x => Formula.encode (u x)) := by
  have body : Valid w l (fun x => Formula.body (u x)) :=
    Valid.pick a.strict
      (fun x b => if b then .pos (u x).value.poly else .neg (.pos (-(u x).value.poly)))
      (fun b => by cases b;exact .neg (.pos (a.value.neg d));exact .pos a.value)
  have chk (j : Nat) (hj : j < 14) :
      Valid w l (fun x => Formula.check (condAt (u x) j).1 (condAt (u x) j).2.poly) := by
    have p := Valid.pos (a.gate j hj)
    have n := Valid.pos ((a.gate j hj).neg d)
    exact Valid.pick (a.check j hj) (fun x b => Formula.check b (condAt (u x) j).2.poly)
      (fun b => by cases b;exact .conj p.neg n.neg;exact p;exact n)
  have ante := Valid.pick a.length
    (fun x n => Formula.all ((List.range (min n 14)).map fun j =>
      Formula.check (condAt (u x) j).1 (condAt (u x) j).2.poly))
    (fun n => Valid.all d _ (fun j m => chk j (by
      have := List.mem_range.mp m
      omega)))
  apply (ante.conj body.neg).neg.change
  intro x
  dsimp only [Formula.encode]
  conv_rhs =>
    arg 1;arg 1;arg 1
    rw [← gate_list (u x) (a.gates x),List.map_map]
  rfl

end
end Bloom.Search.Binary.Turn
