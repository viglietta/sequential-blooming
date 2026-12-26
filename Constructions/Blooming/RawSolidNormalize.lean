import Blooming.RawSolidData
import Blooming.Compose

namespace Bloom.Plan.Raw
open Spatial Target Pattern
variable {n : Nat} (r : Raw n)
noncomputable section

def factor (f : Face n) := 1 / mag (real (r.normal f))
def plane (f : Face n) := dir (real (r.normal f))
def level (f : Face n) := r.factor f * (r.offset f : ℝ)

theorem cast_dot (p q : PointQ) : (qdot p q : ℝ) = dot (real p) (real q) := by
  simp [qdot,dot,real]

theorem plane_dot (f : Face n) (p : V) :
    dot (r.plane f) p = r.factor f * dot (real (r.normal f)) p :=
  dot_left ..

namespace Signs
variable {r} (s : r.Signs)
include s

theorem occurs (f : Face n) : ∃ x ∈ vertices n, f ∈ corners x := by
  cases f with
  | none => exact ⟨core n 0,core_mem ..,List.mem_cons_self⟩
  | some h =>
    obtain ⟨x,hx,a,_⟩ := corner_kept s.positive h
    exact ⟨x,hx,a⟩

theorem exact_raw {x} (hx : x ∈ vertices n) {f : Face n} (hf : f ∈ corners x) :
    dot (real (r.normal f)) (real (r.locate x)) = (r.offset f : ℝ) := by
  rw [← cast_dot,s.tight x hx f hf]

theorem strict_raw {x} (hx : x ∈ vertices n) {f : Face n} (hf : f ∉ corners x) :
    dot (real (r.normal f)) (real (r.locate x)) < (r.offset f : ℝ) := by
  rw [← cast_dot]
  exact_mod_cast s.slack x hx f hf

theorem normal_pos (f : Face n) : 0 < Spatial.sq (real (r.normal f)) := by
  obtain ⟨x,hx,a⟩ := s.occurs f
  obtain ⟨y,hy,b,_⟩ := corner_next s.positive hx a
  have h := s.exact_raw hx a
  have p := s.strict_raw hy b
  refine (Spatial.nonneg _).lt_of_ne ?_
  intro e
  rw [sq_zero e.symm] at h p
  simp only [dot,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] at h p
  exact p.ne h

theorem factor_pos (f : Face n) : 0 < r.factor f :=
  one_div_pos.mpr (mag_pos (s.normal_pos f))

theorem unit (f : Face n) : Spatial.sq (r.plane f) = 1 := dir_unit (s.normal_pos f)

theorem equal {x} (hx : x ∈ vertices n) {f : Face n} (hf : f ∈ corners x) :
    dot (r.plane f) (real (r.locate x)) = r.level f := by
  rw [plane_dot,s.exact_raw hx hf,level]

theorem strict {x} (hx : x ∈ vertices n) {f : Face n} (hf : f ∉ corners x) :
    dot (r.plane f) (real (r.locate x)) < r.level f := by
  rw [plane_dot,level]
  exact mul_lt_mul_of_pos_left (s.strict_raw hx hf) (s.factor_pos f)

theorem incident_forms {x} (hx : x ∈ vertices n) {f g : Face n}
    (hf : f ∈ corners x) (hg : g ∈ corners x) (ne : g ≠ f) :
    0 < 1 + dot (r.plane f) (r.plane g) := by
  obtain ⟨y,hy,b,c⟩ := corner_next s.positive hx hf
  have nz : r.plane f + r.plane g ≠ 0 := by
    intro z
    have orth (v : V) : dot (r.plane f) v + dot (r.plane g) v = 0 := by
      rw [dot_swap (r.plane f),dot_swap (r.plane g),← dot_plus,z]
      simp [dot]
    have atX := orth (real (r.locate x))
    have atY := orth (real (r.locate y))
    rw [s.equal hx hf,s.equal hx hg] at atX
    rw [s.equal hy (c g hg ne)] at atY
    exact (s.strict hy b).ne (add_right_cancel (atY.trans atX.symm))
  have p := (Spatial.nonneg (r.plane f + r.plane g)).lt_of_ne
    (fun h => nz (sq_zero h.symm))
  have a : dot (r.plane f) (r.plane f) = 1 := s.unit f
  have b : dot (r.plane g) (r.plane g) = 1 := s.unit g
  rw [Spatial.sq,dot_plus,dot_swap _ (r.plane f),dot_swap _ (r.plane g),
    dot_plus,dot_plus,a,b,dot_swap (r.plane g)] at p
  linarith

end Signs
end
end Bloom.Plan.Raw
