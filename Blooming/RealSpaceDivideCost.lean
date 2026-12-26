import Blooming.RealSpaceOracle
namespace Bloom.Search.RealSpace.Budget
open Polynomial
variable {n : Nat} {r : Packet n} {k h c d : Nat} {a b : Code} {f : Ask}

theorem Coeff.trim (x : Coeff r a k c) : Coeff r a.trim k c := by
  intro i hi
  dsimp only [Code.trim]
  split
  · exact x i hi
  exact Scalar.zero

namespace Box
theorem trim (x : Box r a k d c) : Box r a.trim k d c := by
  obtain ⟨_,p⟩ := x.correct
  exact ⟨x.deg_le,x.ok.trim,_,p.trim⟩

theorem shrink_eq (x : Box r a k d c) (oracle : Exact r h f) (e : k ≤ h) (u : d ≤ c) :
    shrinkCode f a = a.trim := by
  unfold shrinkCode Code.trim
  rw [x.degree oracle e u]

def untrimmed (a b : Code) :=
  let m := Code.mon (a.degree-b.degree) (a.lead.mul b.lead.inv)
  a.sub (m.mul b)

theorem untrimmed_bound (x : Box r a k 128 510) (y : Box r b k 128 510) :
    Box r (untrimmed a b) (k+517) 256 510 := by
  obtain ⟨_,p⟩ := x.correct
  obtain ⟨_,q⟩ := y.correct
  have u := x.ok a.degree (x.deg_le.trans (by decide))
  have v := y.ok b.degree (y.deg_le.trans (by decide))
  have w := (u.up (Nat.le_succ _)).mul v.inv
  refine ⟨?_,(x.ok.up (by omega : k ≤ k+516)).sub
    ((Coeff.mon _ w).mul (y.ok.up (by omega)) (by decide)),_,p.sub
    ((Code.rep_mon _ _).mul q)⟩
  simp only [untrimmed,Code.sub,Code.mul,Code.mon]
  have := x.small
  have := y.small
  have := x.deg_le
  omega

theorem shift_eq (x : Box r a k 128 510) (y : Box r b k 128 510)
    (oracle : Exact r h f) (room : k+517 ≤ h) :
    shift f a b = a.step b := by
  unfold shift lead
  rw [x.degree oracle (by omega) (by decide),y.degree oracle (by omega) (by decide)]
  exact (x.untrimmed_bound y).shrink_eq oracle room (by decide)

theorem step (x : Box r a k 128 510) (y : Box r b k 128 510)
    (e : ¬(a.index = none ∨ b.index = none ∨ a.degree < b.degree)) :
    Box r (a.step b) (k+517) 128 510 := by
  have v := (x.untrimmed_bound y).trim
  refine ⟨?_,v.ok,v.correct⟩
  obtain ⟨p,l⟩ := x.correct
  obtain ⟨q,u⟩ := y.correct
  simp only [l.zero,u.zero,l.degree,u.degree,not_or,not_lt] at e
  have ht : (untrimmed a b).Rep (p-Code.pivot p q*q) := by
    refine l.sub (Code.Rep.mul ?_ u)
    have d := Code.rep_mon (a.degree-b.degree) (a.lead.mul b.lead.inv)
    rw [l.degree,u.degree]
    rw [K.val,K.val,l.lead,u.lead,l.degree,u.degree] at d
    exact d
  change (untrimmed a b).degree ≤ _
  rw [ht.degree]
  exact le_trans (natDegree_le_of_degree_le
    ((Code.shrink e.1 e.2.1 e.2.2).le.trans degree_le_natDegree)) (l.bound.trans x.small)

set_option maxRecDepth 4000 in
theorem loop (x : Box r a k 128 510) (y : Box r b k 128 510)
    (oracle : Exact r h f) (j : Nat) (room : 517*j+k ≤ h) :
    divLoop f b j a = Code.divLoop b j a ∧
    Box r (Code.divLoop b j a) (517*j+k) 128 510 := by
  induction j generalizing a k with
  | zero => simpa only [divLoop,Code.divLoop,Nat.mul_zero,Nat.zero_add,true_and]
  | succ j ih =>
    rw [divLoop,Code.divLoop,x.index oracle (by omega) (by decide),
      y.index oracle (by omega) (by decide),x.degree oracle (by omega) (by decide),
      y.degree oracle (by omega) (by decide)]
    split
    · exact ⟨rfl,x.up (by omega) le_rfl⟩
    next e =>
      rw [x.shift_eq y oracle (by omega)]
      obtain ⟨l,u⟩ := ih (x.step y e) (y.up (by omega) le_rfl) (by omega)
      exact ⟨l,u.up (by omega) le_rfl⟩

theorem rem (x : Box r a k 128 510) (y : Box r b k 128 510)
    (oracle : Exact r h f) (room : 67000+k ≤ h) :
    Budget.rem f a b = a.rem b ∧ Box r (a.rem b) (67000+k) 128 510 := by
  have := x.small
  obtain ⟨e,p⟩ := x.loop y oracle (a.cap+1) (by omega)
  rw [Budget.rem,e,p.shrink_eq oracle (by omega) (by decide)]
  exact ⟨rfl,p.trim.up (by omega) le_rfl⟩

theorem rem_tight (x : Box r a k 128 510) (y : Box r b k 63 510)
    (oracle : Exact r h f) (room : 67000+k ≤ h) (nz : b.index ≠ none) :
    Budget.rem f a b = a.rem b ∧ Box r (a.rem b) (67000+k) 63 510 := by
  obtain ⟨e,p⟩ := x.rem (y.up le_rfl (by decide)) oracle room
  refine ⟨e,?_,p.ok,p.correct⟩
  obtain ⟨_,u⟩ := x.correct
  obtain ⟨_,v⟩ := y.correct
  unfold Code.rem
  have l := v.divLoop _ u (fun _ => Nat.lt_succ_of_le u.bound)
  change (Code.divLoop b (a.cap+1) a).degree ≤ _
  rw [l.degree]
  exact le_trans (natDegree_le_of_degree_le
    ((degree_mod_lt _ (mt v.zero.mpr nz)).le.trans degree_le_natDegree)) (v.bound.trans y.small)

end Box
end Bloom.Search.RealSpace.Budget
