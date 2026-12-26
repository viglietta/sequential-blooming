import BloomSurface

namespace Bloom.Checking.Geometry.Vertex
open Bloom Spatial
noncomputable section
set_option maxHeartbeats 1200000
variable {p q : V}

def gap (u : V) (z : ℝ) (p : V) := z - dot u p

def preserves {n : Nat} (d : Solid n) (p q : V) := ∀ f, d.onFace f p → d.onFace f q

theorem vertex_test {n : Nat} (D : Solid n) (hp : D.contains p) :
    D.vertex p ↔ ∀ q, D.contains q → preserves D p q → p = q := by
  constructor
  · intro vert q hq all
    let limit (f : Fin (n+1)) := if dot (D.plane f) p < D.offset f then
      gap (D.plane f) (D.offset f) p / (gap (D.plane f) (D.offset f) q + 1) else 1
    have gt (f : Fin (n+1)) : 0 < limit f := by
      have z : 0 ≤ gap (D.plane f) (D.offset f) q := sub_nonneg.mpr (hq f)
      unfold limit
      split
      · rename_i l
        exact div_pos (sub_pos.mpr l) (by linarith)
      · exact zero_lt_one
    obtain ⟨i,_,small⟩ := Finset.exists_min_image Finset.univ limit Finset.univ_nonempty
    let t := min (limit i) 1
    have pos : 0 < t := lt_min (gt i) zero_lt_one
    have m : t ≤ 1 := min_le_right _ _
    have lo (f : Fin (n+1)) :
        t * gap (D.plane f) (D.offset f) q ≤ gap (D.plane f) (D.offset f) p := by
      by_cases b : dot (D.plane f) p < D.offset f
      · have z : 0 ≤ gap (D.plane f) (D.offset f) q := sub_nonneg.mpr (hq f)
        have h : t ≤ limit f := (min_le_left _ _).trans (small f (Finset.mem_univ _))
        unfold limit at h
        rw [ite_eq_left b] at h
        have l := (le_div_iff₀ (by linarith : 0 < gap (D.plane f) (D.offset f) q + 1)).mp h
        linarith
      · have e := (hp f).eq_or_lt.resolve_right b
        have l := (all f ⟨hp,e⟩).2
        simp [gap,l,e]
    let u := p + t • (p-q)
    let v := p - t • (p-q)
    have minus (f : Fin (n+1)) : dot (D.plane f) u ≤ D.offset f := by
      have b := lo f
      have z := mul_nonneg pos.le (sub_nonneg.mpr (hp f))
      simp only [gap] at b
      simp [u,dot] at b z ⊢
      linarith
    have plus (f : Fin (n+1)) : dot (D.plane f) v ≤ D.offset f := by
      have b := mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr (hp f))
      have z := mul_nonneg pos.le (sub_nonneg.mpr (hq f))
      simp [v,dot] at b z ⊢
      linarith
    have e := vert.2 u v minus plus (by dsimp [u,v]; abel)
    have e' : (t+t) • (p-q) = 0 := by
      rw [add_smul]
      have j := sub_eq_zero.mpr e
      dsimp [u,v] at j
      calc
        _ = p+t • (p-q) - (p-t • (p-q)) := by abel
        _ = 0 := j
    exact sub_eq_zero.mp ((smul_eq_zero.mp e').resolve_left (add_pos pos pos).ne')
  · intro test
    refine ⟨hp,?_⟩
    intro y z hy hz e
    have hit (f) (a : D.onFace f p) :
        D.onFace f y ∧ D.onFace f z := by
      have k : dot (D.plane f) y + dot (D.plane f) z = D.offset f + D.offset f := by
        rw [← dot_plus,e,dot_plus,a.2]
      exact ⟨⟨hy,by linarith [hy f,hz f]⟩,⟨hz,by linarith [hy f,hz f]⟩⟩
    exact (test y hy (fun f a => (hit f a).1)).symm.trans (test z hz (fun f a => (hit f a).2))

end
end Bloom.Checking.Geometry.Vertex
