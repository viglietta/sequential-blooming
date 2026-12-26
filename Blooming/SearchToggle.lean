import Blooming.SearchClocks
import Bridge.GateAdvance

namespace Bloom.Search.Binary.Local
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps
open GateInit
variable {n : Nat}

def extended (b : Bool) (a : Pose n) : Pose (n+1) := Fin.cases b a

theorem extend_hinges (b : Bool) (a : Pose n) :
    Bridge.hinges (extended b a) = (!b) :: Bridge.hinges a := by
  rw [Bridge.hinges,List.ofFn_succ]; rfl

theorem forced_step (a b : Pose n) :
    ExchangeScan.Exchange (extended true a) (extended false b) ↔
      ∃ j, a j = false ∧ b = toggle a j := by
  constructor
  · rintro ⟨i,j,_,_,aj,bj,h⟩
    have jne : j ≠ 0 := by rintro rfl; contradiction
    have eq : i = 0 := by
      by_contra no
      have bad := h 0 (Ne.symm no) (Ne.symm jne)
      contradiction
    subst i
    cases j using Fin.cases with
    | zero => exact (jne rfl).elim
    | succ j =>
      change a j = false at aj
      change b j = true at bj
      refine ⟨j,aj,?_⟩
      funext k
      by_cases e : k = j
      · subst k; simp [toggle,aj,bj]
      · rw [toggle,ite_eq_right e]
        exact (h k.succ k.succ_ne_zero (fun z => e (Fin.succ_inj.mp z))).symm
  · rintro ⟨j,aj,rfl⟩
    refine ⟨0,j.succ,rfl,rfl,aj,?_,?_⟩
    · change toggle a j j = true
      simp [toggle,aj]
    intro k ne p
    cases k using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ k =>
      change a k = toggle a j k
      rw [toggle,ite_eq_right (fun h => p (congrArg Fin.succ h))]

def changeBit (a b : Pose n) :=
  ExchangeScan.scan (Bridge.hinges (extended true a)) (Bridge.hinges (extended false b))

theorem one (a b : Pose n) :
    (changeBit a b || changeBit b a) = (candidate a b).isSome := by
  rw [Bool.eq_iff_iff,Bool.or_eq_true,changeBit,changeBit,ExchangeScan.masks,
    ExchangeScan.masks,forced_step,forced_step,Option.isSome_iff_exists]
  constructor
  · rintro (⟨i,_,rfl⟩|⟨i,_,rfl⟩)
    · exact ⟨i,(candidate_eq ..).mpr rfl⟩
    · exact ⟨i,(candidate_eq ..).mpr (toggle_self ..).symm⟩
  · rintro ⟨i,h⟩
    obtain rfl := (candidate_eq ..).mp h
    cases e : a i
    · exact .inl ⟨i,e,rfl⟩
    · exact .inr ⟨i,by simp [toggle,e],(toggle_self ..).symm⟩

theorem change_time {k : Word → Nat} {a b : ∀ z, Pose (k z)}
    (ha : PolyTime (fun z => Bridge.hinges (a z))) (hb : PolyTime (fun z => Bridge.hinges (b z))) :
    PolyTime (fun z => [changeBit (a z) (b z)]) := by
  refine polyTime_congr (fun z => ?_) (polyTime_comp (g:=GateBit.Scan.word)
    GateBit.Scan.poly (pair_poly (cat_poly (const_poly [false]) ha) (cat_poly (const_poly [true]) hb)))
  rw [GateBit.Scan.spec,changeBit,extend_hinges,extend_hinges]; rfl

theorem one_time {k : Word → Nat} {a b : ∀ z, Pose (k z)}
    (ha : PolyTime (fun z => Bridge.hinges (a z))) (hb : PolyTime (fun z => Bridge.hinges (b z))) :
    PolyTime (fun z => [(candidate (a z) (b z)).isSome]) :=
  polyTime_congr (fun z => congrArg (fun t => [t]) (one (a z) (b z)))
    (bool_poly (· || ·) (change_time ha hb) (change_time hb ha))

end Bloom.Search.Binary.Local
