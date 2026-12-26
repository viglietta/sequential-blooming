import Blooming.RealSpaceFormula

namespace Bloom.Search.RealSpace
open Spatial Polynomial
noncomputable section
namespace Formula

def all : List Formula → Formula
  | [] => .pos 1
  | p::ps => .conj p (all ps)

def check (c : Check) (p : ℝ[X]) :=
  match c with
  | .pos => pos p
  | .neg => pos (-p)
  | .zero => conj (neg (pos p)) (neg (pos (-p)))

def body (u : Test) :=
  if u.strict then pos u.value.poly else neg (pos (-u.value.poly))

def encode (u : Test) :=
  neg (conj (all (u.gate.map fun z => check z.1 z.2.poly)) (neg (body u)))

def combine (q : List Test) := all (q.map encode)

theorem all_ok (us : List Formula) (t : ℝ) :
    (all us).run t ↔ ∀ u ∈ us, u.run t := by
  induction us <;> simp [all,run, *]

theorem check_ok (c : Check) (p : P) (t : Time) :
    (check c p.poly).run t.val ↔ c.run (p.val t) := by
  cases c <;> simp [check,Check.run,run,P.poly_eval]
  grind

theorem body_ok (u : Test) (t : Time) :
    (body u).run t.val ↔ Good u.strict (u.value.val t) := by
  cases h : u.strict <;> simp [body,h,Good,run,P.poly_eval]
  grind

theorem encode_ok (u : Test) (t : Time) :
    (encode u).run t.val ↔ u.holds t := by
  simp only [encode,run,all_ok,List.forall_mem_map,check_ok,body_ok,Test.holds]
  tauto

theorem combine_ok (q : List Test) (t : Time) :
    (combine q).run t.val ↔ ∀ u ∈ q, u.holds t := by
  simp only [combine,all_ok,List.forall_mem_map,encode_ok]

theorem Small.pos {p : ℝ[X]} (h : p.natDegree ≤ 16) : (Formula.pos p).Small := by
  by_cases e : p = 0 <;> simp [Small,factors,e,h]

theorem Small.conj {a b : Formula} (x : a.Small) (y : b.Small) : (a.conj b).Small :=
  List.forall_mem_append.mpr ⟨x,y⟩
theorem Small.neg {a : Formula} (x : a.Small) : a.neg.Small := x

theorem small_all (us : List Formula) (h : ∀ u ∈ us, u.Small) : (all us).Small := by
  induction us with
  | nil => exact Small.pos (by simp)
  | cons a as ih =>
    rw [List.forall_mem_cons] at h
    exact h.1.conj (ih h.2)

theorem small_check (c : Check) (p : P) (h : p.deg ≤ 16) : (check c p.poly).Small := by
  have a := p.degree.trans h
  have b : (-p.poly).natDegree ≤ 16 := by simpa using a
  cases c
  · exact (Small.pos a).neg.conj (Small.pos b).neg
  · exact Small.pos a
  exact Small.pos b

theorem small_encode (u : Test) (h : u.small) : (encode u).Small := by
  apply Small.neg
  apply Small.conj
  · apply small_all
    rw [List.forall_mem_map]
    exact fun g hg => small_check _ _ (h.2 g hg)
  apply Small.neg
  have a := u.value.degree.trans h.1
  unfold body
  split
  · exact Small.pos a
  exact (Small.pos (by simpa using a : (-u.value.poly).natDegree ≤ 16)).neg

theorem small_combine {q : List Test} (h : ∀ u ∈ q, u.small) : (combine q).Small := by
  apply small_all
  rw [List.forall_mem_map]
  exact fun u hu => small_encode _ (h u hu)

end Formula
end
end Bloom.Search.RealSpace
