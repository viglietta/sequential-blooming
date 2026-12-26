import Blooming.RealSpaceFormulaCost

namespace Bloom.Search.RealSpace.Budget
variable {n : Nat} {r : Packet n} {k h : Nat} {a : Sentence} {f : Ask} {b : Code}

theorem Light.apply (u : Light r k a) (x : Box r b k 63 511) (nz : b.index ≠ none)
    (oracle : Exact r h f) (room : 69000*count a+k ≤ h)
    (H J : Code → ℤ) (ok : ∀ q, Box r q (69000*count a+k) 63 510 → H q = J q) :
    ∀ q, Box r q k 63 510 → applyTo f b a H q = a.applyTo b J q := by
  induction a generalizing H J k with
  | pos p =>
    intro q y
    have z : Box r p k 16 510 := Box.lower u (by decide)
    have l := z.mul y (by decide)
    have r := (z.mul z (by decide)).mul (y.up (by omega) le_rfl) (by decide)
    rw [count] at room ok
    have m := x.lower (by decide : 510 ≤ 511)
    obtain ⟨el,pl⟩ := (l.up le_rfl (by decide : 16+63 ≤ 128)).rem_tight
      (m.up (by omega) le_rfl) oracle (by omega) nz
    obtain ⟨er,pr⟩ := (r.up le_rfl (by decide : 16+16+63 ≤ 128)).rem_tight
      (m.up (by omega) le_rfl) oracle (by omega) nz
    rw [applyTo,Sentence.applyTo,el,er,ok _ (pl.up (by omega) le_rfl),
      ok _ (pr.up (by omega) le_rfl)]
  | neg a ih =>
    intro q y
    rw [count] at room ok
    rw [applyTo,Sentence.applyTo,ih u x room H J ok q y,ok q (y.up (by omega) le_rfl)]
  | conj a d l j =>
    rw [count] at room ok
    rw [Nat.mul_add] at room ok
    intro q y
    rw [applyTo,Sentence.applyTo]
    apply j u.2 x (by omega) _ _ _ q y
    intro v z
    have e : k ≤ 69000*count d+k := by omega
    exact l (u.1.up e) (x.up e le_rfl) (by omega) _ _
      (fun w t => ok _ (t.up (by omega) le_rfl)) v z

theorem Light.count_eq (u : Light r k a) (x : Box r b k 63 511) (nz : b.index ≠ none)
    (oracle : Exact r h f) (room : 9000000+69000*count a+k ≤ h) :
    applyTo f b a (query f b) Code.one = a.count b := by
  exact u.apply x nz oracle (by omega) (query f b) (Code.query b)
    (fun _ z => (x.up (by omega) le_rfl).query z oracle (by omega)) Code.one
    ⟨by decide,.one,_,Code.rep_one⟩

theorem any_eq {A : Type} {xs : List A} {v w : A → Bool}
    (e : ∀ x ∈ xs, v x = w x) : xs.any v = xs.any w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at e
    rw [List.any_cons,List.any_cons,e.1,ih e.2]

theorem Light.solveAt (u : Light r k a) (lo : 1 ≤ k)
    (oracle : Exact r h f) (room : 9200000+69000*count a+k ≤ h) :
    Budget.solveAt f a = a.succeeds := by
  obtain ⟨eq,w⟩ := u.list oracle (by omega) lo
  unfold Budget.solveAt Sentence.succeeds
  rw [eq]
  apply any_eq
  intro p hp
  apply any_eq
  intro q hq
  obtain ⟨l,lp⟩ := w p hp
  obtain ⟨g,gq⟩ := w q hq
  obtain ⟨e,z⟩ := l.probe g oracle (by omega)
  obtain ⟨_,ap⟩ := l.correct
  obtain ⟨_,aq⟩ := g.correct
  have nz := mt (Sentence.probe_rep ap aq).zero.mp
    (probe_ne (mt ap.zero.mpr lp) (mt aq.zero.mpr gq))
  have t := ((u.clocked lo).up (by omega : k ≤ 1030+k)).count_eq z nz oracle
    (by simp only [Sentence.clocked,count];omega)
  simp only [e,t]
end Bloom.Search.RealSpace.Budget
