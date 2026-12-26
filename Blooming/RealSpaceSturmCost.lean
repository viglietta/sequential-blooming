import Blooming.RealSpaceDivideCost
namespace Bloom.Search.RealSpace.Budget.Box
variable {n : Nat} {r : Packet n} {k h : Nat} {a b : Code} {f : Ask}

theorem ends (x : Box r a k 128 510) (oracle : Exact r h f) (u : k ≤ h) :
    left f a = a.left ∧ right f a = a.right := by
  have d := x.degree oracle u (by decide)
  have e : f a.lead = a.lead.sign := oracle _ ((x.ok _ (x.deg_le.trans (by decide))).up u)
  unfold left right lead signAt
  rw [d]
  change f (a.get a.degree) = _ at e
  rw [e]
  exact ⟨rfl,rfl⟩

theorem chain (x : Box r a k 128 510) (y : Box r b k 128 510)
    (oracle : Exact r h f) (j : Nat) (room : 67001*j+k ≤ h) :
    (Budget.chain f j a b).map (left f) = (Code.chain j a b).map Code.left ∧
    (Budget.chain f j a b).map (right f) = (Code.chain j a b).map Code.right := by
  induction j generalizing a b k with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have u : k ≤ h := by omega
    obtain ⟨l,v⟩ := x.ends oracle u
    rw [Budget.chain,Code.chain,x.index oracle u (by decide)]
    split
    · exact ⟨rfl,rfl⟩
    obtain ⟨eq,cap⟩ := x.neg.rem (y.up (Nat.le_succ _) le_rfl) oracle (by omega)
    obtain ⟨p,q⟩ := ih (y.up (by omega) le_rfl) cap (by omega)
    simp only [eq,List.map_cons,l,v,p,q,true_and]

theorem query (x : Box r a k 63 511) (y : Box r b k 63 510)
    (oracle : Exact r h f) (room : 9000000+k ≤ h) :
    Budget.query f a b = Code.query a b := by
  have v := (x.deriv (by decide)).mul (y.up (Nat.le_succ _) le_rfl) (by decide)
  have d := v.small
  have u : Box r a (k+1+514) 128 510 :=
    (x.lower (by decide : 510 ≤ 511)).up (by omega) (by decide)
  obtain ⟨l,g⟩ := u.chain (v.up le_rfl (by decide)) oracle
    ((a.deriv.mul b).cap+2) (by omega)
  unfold Budget.query Code.query Code.sturm
  dsimp only
  rw [l,g]

theorem probe (x : Box r a k 16 512) (y : Box r b k 16 512)
    (oracle : Exact r h f) (room : 1030+k ≤ h) :
    Budget.probe f a b = Sentence.probe a b ∧
    Box r (Sentence.probe a b) (1030+k) 63 511 := by
  have p := x.mul y (by decide)
  unfold Budget.probe Sentence.probe
  dsimp only
  rw [p.degree oracle (by omega) (by decide)]
  refine ⟨rfl,?_⟩
  split
  · exact (p.lower (by decide : 511 ≤ 512)).up (by omega) (by decide)
  have t := p.deriv (by decide)
  exact (((p.lower (by decide : 511 ≤ 512)).up (Nat.le_succ _) le_rfl).mul t
    (by decide)).up (by omega) le_rfl

end Bloom.Search.RealSpace.Budget.Box
