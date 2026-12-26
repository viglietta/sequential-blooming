import Blooming.RealSpaceBudget
import Blooming.RadicalBits
import Blooming.SearchDrawing

namespace Bloom.Search.RealSpace.Budget
open Radical.Bits
variable {u v n : Nat}

private theorem abs_le (a : ℤ) (d : Nat) :
    (a / (↑(Nat.gcd a.natAbs d) : ℤ)).natAbs ≤ a.natAbs := by
  have p : (↑(Nat.gcd a.natAbs d) : ℤ) ∣ a := Int.gcd_dvd_left a d
  rw [Int.natAbs_ediv_of_dvd p]
  exact Nat.div_le_self _ _

private theorem prod {a b : Nat} (ha : a < 2^u) (hb : b < 2^v) :
    a*b < 2^(u+v) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt ha.le hb (by positivity)

theorem narrow_up {q : ℚ} (h : Narrow u q) (p : u ≤ v) : Narrow v q :=
  ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide) p),
    h.2.trans_le (Nat.pow_le_pow_right (by decide) p)⟩

theorem narrow_mul {p q : ℚ} (a : Narrow u p) (b : Narrow v q) : Narrow (u+v) (p*q) := by
  rw [Narrow,Rat.num_mul,Rat.den_mul]
  refine ⟨lt_of_le_of_lt (abs_le ..) ?_,lt_of_le_of_lt (Nat.div_le_self ..) (prod a.2 b.2)⟩
  rw [Int.natAbs_mul]
  exact prod a.1 b.1

theorem narrow_add {p q : ℚ} (a : Narrow u p) (b : Narrow v q) :
    Narrow (u+v+1) (p+q) := by
  rw [Narrow,Rat.num_add,Rat.den_add]
  have d := prod a.2 b.2
  rw [pow_succ]
  refine ⟨lt_of_le_of_lt (abs_le ..) (lt_of_le_of_lt (Int.natAbs_add_le ..) ?_),
    lt_of_le_of_lt (Nat.div_le_self ..) (by omega)⟩
  have h := prod a.1 b.2
  have l := prod b.1 a.2
  rw [Nat.add_comm v u] at l
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  omega

theorem norm_bits (d : Table n) (h : ∀ p, Narrow u (d p)) (f : Face n) :
    Narrow (6*u+2) (normSq d f) := by
  rw [show 6*u+2 = (u+u+(u+u)+1)+(u+u)+1 by omega]
  exact narrow_add (narrow_add (narrow_mul (h _) (h _)) (narrow_mul (h _) (h _)))
    (narrow_mul (h _) (h _))

theorem data_width (d : Target.Drawing n) (p : Param n) :
    Narrow d.word.length (d.packet.data p) := by
  have small (ps : List (Param n)) (h : p ∈ ps) :
      (Binary.rational (d.packet.data p)).length ≤ (Binary.values d.packet.data ps).length := by
    induction ps with
    | nil => contradiction
    | cons a ps ih =>
      simp only [Binary.values,List.flatMap_cons,List.length_append]
      rcases List.mem_cons.mp h with rfl|k
      · exact Nat.le_add_right ..
      exact le_trans (ih k) (Nat.le_add_left ..)
  have l := small _ (Binary.mem_fields p)
  have q := (Binary.drawing_header d).2
  rw [Binary.header,List.length_append] at q
  simp only [Binary.rational,List.length_cons,List.length_append,Binary.natural_length] at l
  exact ⟨lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega)),
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))⟩

def bits (w : Nat) := 6*w+10

theorem literal_width (d : Target.Drawing n) {q : ℚ} (h : Literal d.packet q) :
    Narrow (bits d.word.length) q := by
  unfold bits
  rcases h with ⟨p,rfl⟩|⟨i,hi,rfl⟩|e
  · exact narrow_up (data_width d p) (by omega)
  · apply narrow_up (u:=10) _ (by omega)
    norm_num [Narrow]
    omega
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp e
  exact narrow_up (norm_bits _ (data_width d) f) (by omega)

end Bloom.Search.RealSpace.Budget
