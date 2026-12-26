import Blooming.RawSolid

namespace Bloom.Plan
open Target Pattern
open Raw (qdot)

structure Planes (n : Nat) where
  normal : Face n → PointQ
  offset : Face n → ℚ

namespace Planes
variable {n : Nat} (r : Planes n)

def wedge (a b : PointQ) : PointQ :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)

def det3 (a b c : Face n) := qdot (r.normal a) (wedge (r.normal b) (r.normal c))

def det4 (a b c f : Face n) :=
  -r.offset a * r.det3 b c f + r.offset b * r.det3 a c f -
  r.offset c * r.det3 a b f + r.offset f * r.det3 a b c

def minor (x : Triple n) := r.det3 x.1 x.2.1 x.2.2

def test (x : Triple n) (f : Face n) := r.minor x * r.det4 x.1 x.2.1 x.2.2 f

structure Positive (r : Planes n) : Prop where
  positive : 0 < n
  side : ∀ x ∈ vertices n, ∀ f ∉ corners x, 0 < r.test x f

def check := decide (0 < n) && (vertices n).all (fun x =>
  (faces n).all (fun f => decide (f ∈ corners x) || decide (0 < r.test x f)))

theorem check_iff : r.check = true ↔ r.Positive := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true]
  constructor
  · rintro ⟨pos,h⟩
    exact ⟨pos,fun x hx f off => (h x hx f ((face_count n).2.2 f)).resolve_left off⟩
  intro h
  exact ⟨h.positive,fun x hx f _ => or_iff_not_imp_left.mpr (h.side _ hx _)⟩

def numerator (x : Triple n) : PointQ :=
  r.offset x.1 • wedge (r.normal x.2.1) (r.normal x.2.2) +
  r.offset x.2.1 • wedge (r.normal x.2.2) (r.normal x.1) +
  r.offset x.2.2 • wedge (r.normal x.1) (r.normal x.2.1)

def point (x : Triple n) : PointQ := (r.minor x)⁻¹ • r.numerator x

def raw : Raw n := ⟨r.normal,r.offset,r.point⟩

theorem numerator_dot (x : Triple n) (f : Face n) :
    qdot (r.normal f) (r.numerator x) = r.minor x * r.offset f -
      r.det4 x.1 x.2.1 x.2.2 f := by
  simp [qdot,numerator,minor,det4,det3,wedge]
  ring

theorem vanishes {x : Triple n} {f : Face n} (hf : f ∈ corners x) :
    r.det4 x.1 x.2.1 x.2.2 f = 0 := by
  simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl <;> simp only [det4,det3,qdot,wedge] <;> ring

theorem identity {x : Triple n} (nz : r.minor x ≠ 0) (f : Face n) :
    r.test x f = (r.minor x)^2 * (r.offset f - qdot (r.normal f) (r.point x)) := by
  have scale (p q : PointQ) (t : ℚ) : qdot p (t • q) = t * qdot p q := by
    simp [qdot]
    ring
  rw [test,point,scale,r.numerator_dot]
  field_simp
  ring

theorem cramer {x : Triple n} {p : PointQ} (nz : r.minor x ≠ 0)
    (h : ∀ f ∈ corners x, qdot (r.normal f) p = r.offset f) : r.point x = p := by
  have e : r.numerator x = r.minor x • p := by
    rw [numerator,← h x.1 (by simp [corners]),← h x.2.1 (by simp [corners]),
      ← h x.2.2 (by simp [corners])]
    ext <;> simp [minor,det3,qdot,wedge] <;> ring
  rw [point,e,inv_smul_smul₀ nz]

end Planes
end Bloom.Plan
