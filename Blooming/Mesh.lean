import Blooming.MeshEdges
import Blooming.MeshScale

namespace Bloom.Mesh.Frame.Small
noncomputable section
variable {n : Nat} {f : Frame n} {a κ r d h : ℝ} (s : f.Small a κ)
include s

theorem confine (p : f.Feasible a κ r d h) (j : Nat) (hi : j ≤ n) (lo : 0 < j)
    (e : h = f.height j r d) : 788 < r ∧ r < 832 := by
  have z : h ≤ 0 := p.data 0 (Nat.zero_le n)
  have v : 0 ≤ d := by
    linarith only [p.side,mul_nonpos_of_nonneg_of_nonpos s.side.le z]
  constructor
  · by_contra! g
    exact (f.front g v j hi lo.ne').not_ge (e ▸ p.data 0 (Nat.zero_le n))
  by_contra! l
  have y (i : Fin n) : 0 ≤ f.D r i ∧ f.D r i ≤ r := by
    rw [f.line]
    have b := f.inc i
    have m : 0 ≤ r-f.start i := by linarith only [l,(f.band i).2]
    refine ⟨mul_nonneg m (by linarith only [b.1]),?_⟩
    linarith only [mul_le_of_le_one_right m (show f.slope i ≤ 1 by linarith only [b.2]),
      (f.band i).1]
  let i : Fin n := ⟨j-1,by omega⟩
  have w := f.step (r:=r) (d:=d) i
  rw [show i.val+1=j by dsimp [i];omega] at w
  have k : d ≤ r := by
    by_contra! b
    have t := mul_pos (f.pos i) (sub_pos.mpr ((y i).2.trans_lt b))
    linarith only [e,t,w,p.data i.val i.isLt.le]
  have g (i : Fin n) : |d-f.D r i| ≤ r := by
    rw [abs_le]
    constructor <;> linarith only [y i,v,k]
  have pos : 0 ≤ r := v.trans k
  have b := p.endPlane
  unfold guard at b
  linarith only [b,e,(abs_le.mp (f.height_bound hi pos g)).1,
    (abs_le.mp (f.height_bound le_rfl pos g)).2,
    mul_le_mul_of_nonneg_left s.budget pos,mul_le_mul_of_nonneg_left l s.pos.le,s.pos]

theorem complete (p : f.Feasible a κ r d h) (i j : Nat) (v : i < j) (u : j ≤ n)
    (x : h = f.height i r d) (y : h = f.height j r d) :
    j = i+1 ∧ ∃ k : Fin n, k.val = i ∧ f.left a k ≤ r ∧ r ≤ f.right κ k ∧
      d = f.D r k ∧ h = f.ridge k r := by
  obtain ⟨l,b⟩ := s.confine p j u (by omega) y
  let g := f.slice l.le b.le
  have t (k : Nat) (m : k ≤ n) (e : h = f.height k r d) : g.Cell d k := by
    apply (g.exact_cell d k).mp
    refine ⟨m,fun z a => ?_⟩
    unfold g
    rw [f.level,f.level,← e]
    exact p.data z a
  let k : Fin n := ⟨i,by omega⟩
  have eq : d = f.D r k := le_antisymm ((t j u y).2.1 k v)
    ((t i (by omega) x).2.2 k le_rfl)
  have z := (f.adjacent (r:=r) (d:=d) (h:=h) k).mpr ⟨eq,by rw [x,eq];rfl⟩
  have w := ((s.incidence k p z.1 z.2).2.2 j u).mp y
  change j=i ∨ j=i+1 at w
  obtain ⟨m,q,o,c⟩ := (s.clipped k).mp ⟨p,z⟩
  exact ⟨by omega,k,rfl,m,q,o,c⟩

end
end Bloom.Mesh.Frame.Small
