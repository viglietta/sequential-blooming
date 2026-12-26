import Blooming.CompactGraph
import Blooming.OnePause

namespace Bloom.Compact
open Logic
open SingleCut.Marked (valid)
variable {m : Nat} (G : Net m) (a b : Word m)

theorem data_count : N (test G a b) = 10*m + 4*G.length + 16 := by
  have h := count G a b
  unfold N
  omega

theorem filler_size : 2 ≤ Spare.weight (test G a b) (spare m G.length) := by
  have small : 2 ≤ 10 ^ (low G a b).length := by
    have h : 1 ≤ (low G a b).length := by rw [low_length]; omega
    exact Nat.le_trans (show 2 ≤ 10^1 by decide) (Nat.pow_le_pow_right (by decide) h)
  exact small.trans (Spare.suffix (low G a b) [top m G.length] (F m G.length)
    ⟨_,List.mem_cons_self,List.mem_cons_self⟩)

theorem filler_loop (y : Node m) (aux : Aux m G.length → Bool)
    (h : ell (test G a b) (put true y y aux) = (test G a b).T) :
    aux (spare m G.length) = false := by
  let w : Board m G.length := put true y y aux
  obtain ⟨_,_,agree,t⟩ := (exact_sum G a b w).mp h
  have r (i : Fin (m+2)) : bits w (R i) = true := by
    specialize agree i
    rw [match_value,SignedLocal.agreement_exact] at agree
    exact agree.1.trans (beq_self_eq_true _)
  rw [field_value] at t
  have f : w.aux (spare m G.length) = false := by
    have num (xs : List (Fin (m+2))) :
        (xs.map (fun i => (bits w (R i)).toNat)).sum = xs.length := by
      induction xs with
      | nil => rfl
      | cons i is ih => rw [List.map_cons,List.sum_cons,r,ih,List.length_cons,Nat.add_comm]; rfl
    rw [SignedLocal.high,num,List.length_finRange] at t
    cases e : w.aux (spare m G.length) <;> simp_all
  exact f

theorem prepare (ha : valid G a) (hb : valid G b)
    (aux : Aux m G.length → Bool)
    (h : ell (test G a b) (put true (stop b) (stop b) aux) = (test G a b).T) :
    Spare.Prepared (test G a b) (stop b) (spare m G.length) aux := by
  have g := graph G a b ha hb
  have off := filler_loop G a b (stop b) aux h
  let i := spare m G.length
  let t := test G a b
  let w := put true (stop b) (stop b) (Spare.keep i aux)
  have ex : Exit t (put true (stop b) (stop b) aux) :=
    (exit_iff g.bounds _).mpr ⟨rfl,imb_encode _,imb_encode _,h,by simp [put,encode,g.endBit]⟩
  have e : ell t w = t.T + Spare.weight t i :=
    (Spare.excess (t:=t) (i:=i) (put true (stop b) (stop b) aux) off).trans
      (congrArg (· + Spare.weight t i) h)
  have ord : Ordinary t w := by
    apply (valid_put g.bounds ..).mpr
    change t.T ≤ ell t w
    rw [e]
    omega
  exact ⟨rfl,rfl,h,off,filler_size G a b,e ▸ ell_le t w,e,
    ⟨ord,exit_ordinary ex,.inr (.inr (.inl ⟨rfl,rfl,rfl,Spare.flip off⟩))⟩,ex⟩

def LoopReady {k : Nat} {I : Type} [DecidableEq I] (t : Test k I) (y : Word k) :=
  ∃ i, Spare.Inputs t i ∧ ∃ z, Spare.Prepared t y i z

theorem ready (ha : valid G a) (hb : valid G b) : LoopReady (test G a b) (stop b) := by
  have g := graph G a b ha hb
  obtain ⟨aux,h⟩ := witness G a b _ _ g.finish true
  have p := prepare G a b ha hb aux h
  exact ⟨_,p.inputs g.bounds,_,p⟩

theorem shortcut (ha : valid G a) (hb : valid G b) : Spare.Shortcut (test G a b) (stop b) := by
  obtain ⟨i,⟨p,q,r,s⟩,aux,h⟩ := ready G a b ha hb
  exact ⟨i,aux,h,Pause.one_pause p q r s⟩

end Bloom.Compact
