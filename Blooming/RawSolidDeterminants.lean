import Blooming.RawSolidMinors

namespace Bloom.Plan.Planes
open Spatial Target Pattern
open Raw (qdot)
variable {n : Nat} (r : Planes n)

private theorem omitted (x : Triple n) : ∃ f : Face n, f ∉ corners x := by
  by_contra! h
  have sub : faces n ⊆ corners x := fun f _ => h f
  have u := (face_count n).2.1.length_le_of_subset sub
  rw [(face_count n).1,show (corners x).length = 3 from rfl] at u
  omega

namespace Positive
variable {r} (s : r.Positive)
include s

theorem nonzero {x} (hx : x ∈ vertices n) : r.minor x ≠ 0 := by
  obtain ⟨f,hf⟩ := omitted x
  exact left_ne_zero_of_mul ((s.side x hx f hf).ne')

theorem signs : r.raw.Signs := by
  refine ⟨s.positive,?_,?_⟩
  · intro x hx f hf
    have eq := r.identity (s.nonzero hx) f
    rw [test,r.vanishes hf,mul_zero] at eq
    have a := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero 2 (s.nonzero hx))
    exact (sub_eq_zero.mp a).symm
  intro x hx f hf
  have h := s.side x hx f hf
  rw [r.identity (s.nonzero hx)] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (sq_nonneg _))

noncomputable abbrev body := s.signs.body
noncomputable abbrev table : Plan.Table (n:=n) s.body := s.signs.table
theorem input : s.body.Input := s.signs.input
theorem correct : Search.Represents r.raw.packet s.body := s.signs.correct
theorem listed (p : V) :
    p ∈ (vertices n).map (real ∘ r.point) ↔ s.body.vertex p := s.signs.listed p
theorem contained (p : V) : s.body.contains p ↔
    ∀ f : Face n, dot (real (r.normal f)) p ≤ (r.offset f : ℝ) := s.signs.contained p

end Positive

theorem cast_minor (x : Triple n) : (r.minor x : ℝ) =
    dot (real (r.normal x.1)) (cross (real (r.normal x.2.1)) (real (r.normal x.2.2))) := by
  simp [minor,det3,Raw.cast_dot,wedge,cross,real]

theorem necessary_minor {loc : Triple n → PointQ}
    (a : (Raw.mk r.normal r.offset loc).Signs) {x} (hx : x ∈ vertices n) :
    r.minor x ≠ 0 := by
  let v := fun f => real (r.normal f)
  have along {f g k : Face n} (hf : f ∈ corners x) (hg : g ∈ corners x)
      (hk : k ∈ corners x) (ng : g ≠ f) (nk : k ≠ f) :
      ∃ u : V, dot (v f) u < 0 ∧ dot (v g) u = 0 ∧ dot (v k) u = 0 := by
    obtain ⟨y,hy,b,t⟩ := corner_next a.positive hx hf
    refine ⟨real (loc y) - real (loc x),?_⟩
    simp only [Solid.dot_diff,sub_neg,sub_eq_zero]
    exact ⟨(a.exact_raw hx hf).symm ▸ a.strict_raw hy b,
      (a.exact_raw hy (t g hg ng)).trans (a.exact_raw hx hg).symm,
      (a.exact_raw hy (t k hk nk)).trans (a.exact_raw hx hk).symm⟩
  have h := Pattern.simple hx a.positive
  simp only [corners,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  have f : x.1 ∈ corners x := by simp [corners]
  have g : x.2.1 ∈ corners x := by simp [corners]
  have k : x.2.2 ∈ corners x := by simp [corners]
  obtain ⟨u,au,bu,cu⟩ := along f g k (Ne.symm h.1.1) (Ne.symm h.1.2)
  obtain ⟨w,bw,aw,cw⟩ := along g f k h.1.1 (Ne.symm h.2.1)
  obtain ⟨z,cz,az,bz⟩ := along k f g h.1.2 h.2.1
  have b : Spatial.Corner.Basis (v x.1) (v x.2.1) (v x.2.2) u w z :=
    ⟨au,bw,cz,aw,az,bu,bz,cu,cw⟩
  intro eq
  exact b.full (by rw [← r.cast_minor x,eq,Rat.cast_zero])

theorem necessary {loc : Triple n → PointQ}
    (s : (Raw.mk r.normal r.offset loc).Signs) :
    r.Positive ∧ ∀ x ∈ vertices n, r.point x = loc x := by
  have p (x) (hx : x ∈ vertices n) : r.point x = loc x :=
    r.cramer (r.necessary_minor s hx) (s.tight x hx)
  refine ⟨⟨s.positive,?_⟩,p⟩
  intro x hx f hf
  have nz := r.necessary_minor s hx
  rw [r.identity nz,p x hx]
  exact mul_pos (sq_pos_of_ne_zero nz) (sub_pos.mpr (s.slack x hx f hf))

theorem iff_exists : r.Positive ↔ ∃ loc, (Raw.mk r.normal r.offset loc).Signs :=
  ⟨fun h => ⟨r.point,h.signs⟩,fun ⟨_,s⟩ => (r.necessary s).1⟩

theorem direct : r.check = true ↔ r.raw.Signs :=
  r.check_iff.trans ⟨Positive.signs,fun s => (r.necessary (loc:=r.point) s).1⟩

end Bloom.Plan.Planes
