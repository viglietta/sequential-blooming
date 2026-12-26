import Blooming.PanelVacate

namespace Bloom.Spatial.Panel
noncomputable section
theorem full_matrix {a b : V} (u : sq a = 1) (v : sq b = 1)
    (adj : 0 < 1 + dot a b) (x : V) :
    turn (vector a b) 1 x = x + (2*dot a x) • b -
      ((dot a x + dot b x)/(1+dot a b)) • (a+b) := by
  apply unique (cayley ..)
  let q := (dot a x+dot b x)/(1+dot a b)
  have l : (1+dot a b)*q = dot a x + dot b x := by
    unfold q
    field_simp
  have r : dot b a = dot a b := dot_swap b a
  change dot a a = 1 at u
  change dot b b = 1 at v
  rw [Equation,one_smul,vector,left_scale,double_cross]
  simp only [dot_plus,dot_minus,dot_right,r,u,v]
  change x + (2*dot a x) • b - q • (a+b) - x =
    (1 + dot a b)⁻¹ • ((dot a x + 2 * dot a x * dot a b - q * (1 + dot a b) + dot a x) • b -
      (dot b x + 2 * dot a x * 1 - q * (dot a b + 1) + dot b x) • a)
  rw [add_comm (dot a b) 1,mul_comm q,l]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> unfold q <;> field_simp <;> ring

end
end Bloom.Spatial.Panel
