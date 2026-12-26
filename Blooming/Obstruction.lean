import Blooming.Crossing
import Blooming.Reference

namespace Bloom.Spatial
noncomputable section
open Solid
def vec (p : Cert.V ℝ) : V := (p.x,p.y,p.z)
variable {n : Nat} {d : Solid n} {s : Fin n → Time} {a b : Fin (n+1)}
  {r : Cert.Row ℝ}

structure Match (d : Solid n) (s : Fin n → Time) (a b : Fin (n+1)) (r : Cert.Row ℝ) where
  distinct : a ≠ b
  x : V
  y : V
  first : d.onFace a x
  second : d.onFace a y
  left : d.relative s a b x = vec r.x
  right : d.relative s a b y = vec r.y
  c : ℝ
  nz : c ≠ 0
  plane : ∀ p, dot (d.plane b) (vec p) - d.offset b = c * Cert.V.dot r.N (p-r.p)
  patch : ∀ p, Cert.V.dot r.N (p-r.p) = 0 →
    (∀ e ∈ r.edges, 0 < Cert.V.dot (Cert.V.cross r.N (e.2-e.1)) (p-e.1)) →
    d.inside b (vec p)

theorem transverse (inp : d.Input) (g : Match d s a b r) (hit : r.Transverse) :
    ¬ d.motion.Clear s := by
  obtain ⟨pos,neg,⟨t,l,h,e⟩,eq,inside⟩ := hit
  have W : d.relative s a b (mix g.x g.y t) = vec r.hit := by
    rw [d.rel_mix,g.left,g.right,e]
    rfl
  have z := g.patch _ eq inside
  rw [← W] at z
  have x : d.signed s a b g.x = g.c*Cert.V.dot r.N (r.x-r.p) := by
    rw [signed,g.left,g.plane]
  have y : d.signed s a b g.y = g.c*Cert.V.dot r.N (r.y-r.p) := by
    rw [signed,g.right,g.plane]
  have k := blend g.first g.second l.le h.le
  rcases g.nz.lt_or_gt with f|f
  · exact crossing g.distinct (inp.facets _) g.first g.second
      (x.trans_lt (mul_neg_of_neg_of_pos f pos)) (y.symm ▸ mul_pos_of_neg_of_neg f neg) k z
  · exact crossing g.distinct (inp.facets _) g.second g.first
      (y.trans_lt (mul_neg_of_pos_of_neg f neg)) (x.symm ▸ mul_pos f pos) k z

theorem obstruction (inp : d.Input) {u : Pose n} {i : Fin n} {t : Time}
    (g : Match d (time.sweep u i t) a b r) (hit : r.Transverse) :
    ¬ d.motion.Weak u i := fun clear => transverse inp g hit (clear t)

end
end Bloom.Spatial
