import Blooming.CornerBoxSeedWall

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane
open Angular.Fan (Window Profile)
open Mesh.Frame (Point)
variable {n : Nat} {b : Seed n}

namespace Probe

def Cap (w : Window b) :=
  ∀ r ∈ [788,831], ∀ d ∈ [0,8], ∀ h ∈ [-(9/4096),0],
    0 < distance (b.row .T) (lift w.axes ⟨r,d,h⟩)

theorem clearance (w : Window b) (z : 0 ≤ (b.η:ℝ) ∧ (b.η:ℝ) ≤ 1/2)
    (m : Split b) (t : Cap w) : Fresh w.axes b.planes := by
  intro u e k r hr d hd h hh
  let p := lift w.axes ⟨r,d,h⟩
  have l : Slab p := near w hr hd hh
  have v := l.bounds
  have q := l.thin
  obtain ⟨x,a,c,y₁,y₂,y₃,y₄,y₅,y₆⟩ := l.radial
  change 0 < distance (b.half u) p
  rcases u with _|(i|j)
  · norm_num [distance,Seed.half,EmitPlane.Support.base,real,dot]
    linarith only [v]
  · cases i
    case T => exact t r hr d hd h hh
    case C => exact (e .side rfl).elim
    case V => exact (k rfl).elim
    case Q => exact (e (.data 0) rfl).elim
    case guard => exact (e .endPlane rfl).elim
    case P => exact l.mix b.pMix m.left z m
    case R => exact l.mix b.rMix m.right z m
    case E => exact l.thinE z
    case G => exact l.thinG z
    all_goals
      norm_num [distance,Seed.half,Seed.row,EmitPlane.Support.roof,
        EmitPlane.Support.capSeat,real,dot]
      linarith only [a,c,y₁,y₂,y₃,y₄,y₅,y₆,q]
  · exact (e (.data j.succ) rfl).elim

open Compact Compact.Emit
variable {v : Compact.Emit.Fixed} {u : Seed (Logic.N (register v))}

theorem tiny (g : Profile v u) : 0 ≤ (u.η:ℝ) ∧ (u.η:ℝ) ≤ 1/2 := by
  have eq : (u.η:ℝ) = (u.t:ℝ)^6 := by
    simp only [Seed.η,Seed.κ,Rat.cast_mul];ring
  rw [eq]
  refine ⟨by positivity,?_⟩
  exact (pow_le_pow_left₀ g.scale.pos.le g.scale.tiny 6).trans (by norm_num)

theorem reduced (g : Profile v u) (m : Split u) (t : Cap g.window) :
    test u.planes = true ↔ u.planes.Positive := by
  rw [test_iff]
  exact static_iff (by unfold Logic.N; omega) g.small g.window.sound.det
    g.localCert g.seam (clearance _ (tiny g) m t)

end Probe
end
end Bloom.Plan.MeshCert
