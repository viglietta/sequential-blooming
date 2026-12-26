import Blooming.RealSpaceImports

namespace Bloom.Search.RealSpace
open Polynomial Set
noncomputable section
variable {p q : ℝ[X]}

def rootProbe (p q : ℝ[X]) : ℝ[X] :=
  if (p*q).natDegree = 0 then p*q else (p*q) * derivative (p*q)

theorem probe_ne (hp : p ≠ 0) (hq : q ≠ 0) : rootProbe p q ≠ 0 := by
  unfold rootProbe
  split
  · exact mul_ne_zero hp hq
  · exact mul_ne_zero (mul_ne_zero hp hq) (derivative_ne_zero.mpr ‹_›)

theorem probe_deg (hp : p.natDegree ≤ 16) (hq : q.natDegree ≤ 16) :
    (rootProbe p q).natDegree ≤ 63 := by
  have h : (p*q).natDegree ≤ 32 := natDegree_mul_le_of_le hp hq
  unfold rootProbe
  split
  · omega
  · refine le_trans natDegree_mul_le ?_
    have := natDegree_derivative_le (p*q)
    omega

theorem sample_zero (hp : p ≠ 0) (hq : q ≠ 0) {x : ℝ} (hx : p.eval x = 0) :
    x ∈ (rootProbe p q).roots.toFinset := by
  rw [Multiset.mem_toFinset,mem_roots (probe_ne hp hq)]
  unfold IsRoot rootProbe
  split <;> simp only [eval_mul,hx,zero_mul]

theorem sample_gap (hp : p ≠ 0) (hq : q ≠ 0) {a b : ℝ} (lt : a < b)
    (ha : p.eval a = 0) (hb : q.eval b = 0) :
    ∃ y ∈ (rootProbe p q).roots.toFinset, y ∈ Ioo a b := by
  let g := p*q
  have l : g.eval a = 0 := by simp [g,ha]
  have r : g.eval b = 0 := by simp [g,hb]
  have deg : g.natDegree ≠ 0 := by
    intro e
    have c := eq_C_of_natDegree_eq_zero e
    rw [c,eval_C] at l
    have z : g = 0 := c.trans (by rw [l,map_zero])
    exact mul_ne_zero hp hq z
  obtain ⟨y,h,dy⟩ := exists_hasDerivAt_eq_zero (f:=fun x => g.eval x)
    (f':=fun x => g.derivative.eval x) lt
    (continuous_iff_continuousAt.mpr (fun x => (g.hasDerivAt x).continuousAt)).continuousOn
    (l.trans r.symm) (fun x _ => g.hasDerivAt x)
  refine ⟨y,?_,h⟩
  rw [Multiset.mem_toFinset,mem_roots (probe_ne hp hq)]
  change (rootProbe p q).eval y = 0
  rw [rootProbe,ite_eq_right deg,eval_mul]
  exact mul_eq_zero_of_right _ dy

theorem bracket {s : Finset ℝ} {x : ℝ} (l : 0 ∈ s) (r : 1 ∈ s)
    (hx : x ∈ Icc (0:ℝ) 1) (h : x ∉ s) :
    ∃ a ∈ s, ∃ b ∈ s, x ∈ Ioo a b ∧ Ioo a b ⊆ Icc (0:ℝ) 1 ∧
      ∀ z ∈ Ioo a b, z ∉ s := by
  let left := s.filter (· ≤ x)
  let right := s.filter (x ≤ ·)
  have z0 : 0 ∈ left := Finset.mem_filter.mpr ⟨l,hx.1⟩
  have z1 : 1 ∈ right := Finset.mem_filter.mpr ⟨r,hx.2⟩
  obtain ⟨a,ha,top⟩ := left.exists_max_image id ⟨_,z0⟩
  obtain ⟨b,hb,bot⟩ := right.exists_min_image id ⟨_,z1⟩
  obtain ⟨am,al⟩ := Finset.mem_filter.mp ha
  obtain ⟨bm,bl⟩ := Finset.mem_filter.mp hb
  refine ⟨a,am,b,bm,⟨lt_of_le_of_ne al (fun e => h (e ▸ am)),
    lt_of_le_of_ne bl (fun e => h (e.symm ▸ bm))⟩,?_,?_⟩
  · exact fun y hy => ⟨le_trans (top 0 z0) hy.1.le,le_trans hy.2.le (bot 1 z1)⟩
  intro z hz m
  rcases le_total z x with u|u
  · exact hz.1.not_ge (top z (Finset.mem_filter.mpr ⟨m,u⟩))
  exact hz.2.not_ge (bot z (Finset.mem_filter.mpr ⟨m,u⟩))

theorem sample_iff (L : List ℝ[X]) (F : ℝ → Prop) (nz : ∀ p ∈ L, p ≠ 0)
    (lo : X ∈ L) (hi : X-1 ∈ L)
    (stable : ∀ a b : ℝ, (∀ z ∈ Ioo a b, ∀ p ∈ L, p.eval z ≠ 0) →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, F x → F y) :
    (∃ x ∈ Icc (0:ℝ) 1, F x) ↔
      ∃ p ∈ L, ∃ q ∈ L, ∃ x ∈ (rootProbe p q).roots.toFinset, x ∈ Icc (0:ℝ) 1 ∧ F x := by
  classical
  constructor
  · rintro ⟨x,hx,ok⟩
    let s := L.toFinset.biUnion (fun p => p.roots.toFinset)
    have mem (z) : z ∈ s ↔ ∃ p ∈ L, p.eval z = 0 := by
      simp only [s,Finset.mem_biUnion,List.mem_toFinset,Multiset.mem_toFinset]
      exact exists_congr fun p => and_congr_right fun h => mem_roots (nz p h)
    by_cases h : x ∈ s
    · obtain ⟨p,hp,zero⟩ := (mem x).mp h
      exact ⟨p,hp,p,hp,x,sample_zero (nz p hp) (nz p hp) zero,hx,ok⟩
    have a0 := (mem 0).mpr ⟨X,lo,by simp⟩
    have a1 := (mem 1).mpr ⟨X-1,hi,by simp⟩
    obtain ⟨a,ha,b,hb,inside,sub,clear⟩ := bracket a0 a1 hx h
    obtain ⟨p,hp,pa⟩ := (mem _).mp ha
    obtain ⟨q,hq,qb⟩ := (mem _).mp hb
    obtain ⟨y,hy,hy'⟩ := sample_gap (nz p hp) (nz q hq) (inside.1.trans inside.2) pa qb
    exact ⟨p,hp,q,hq,y,hy,sub hy',stable a b
      (fun z hz f hf e => clear z hz ((mem _).mpr ⟨f,hf,e⟩)) x inside y hy' ok⟩
  rintro ⟨_,_,_,_,x,_,hx,h⟩
  exact ⟨x,hx,h⟩

end
end Bloom.Search.RealSpace
