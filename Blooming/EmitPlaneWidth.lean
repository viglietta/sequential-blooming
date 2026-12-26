import Blooming.EmitPlaneConverge

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

open SectionE.SignedRationalNormalization (encode)

private theorem digits_le {n k : ℕ} (h : n < 2^k) : (natBits n).length ≤ k := by
  by_cases e : n = 0
  · simp [e,natBits]
  rw [bits_exact n e,Controller.length_field]
  exact (Nat.log2_lt e).mpr h

private theorem short {p : ℕ} {a : ℕ} {x : ℚ}
    (e : x = Rat.divInt a ((2^p:ℕ):ℤ)) (pos : 0 < (x:ℝ)) (lt : (x:ℝ) < 2) :
    (ratWord x).length ≤ 3*p+11 := by
  have q : 0 < x := by exact_mod_cast pos
  have z : x < 2 := by exact_mod_cast lt
  have D : x.den < 2^(p+1) := by
    rw [e,Rat.den_divInt]
    split
    · exact Nat.one_lt_two_pow (by omega)
    · apply lt_of_le_of_lt (Nat.div_le_self _ _)
      simp only [Int.natAbs_natCast,pow_succ]
      have : 0 < 2^p := by positivity
      omega
  have r := (div_lt_iff₀ (show (0:ℚ) < x.den by exact_mod_cast x.den_pos)).mp
    (lt_of_eq_of_lt (Rat.num_div_den x) z)
  have nlt : x.num < 2*(x.den:ℤ) := by exact_mod_cast r
  have N : x.num.natAbs < 2^(p+1+1) := by
    rw [pow_succ]
    have := Rat.num_pos.mpr q
    omega
  have i := digits_le D
  have j := digits_le N
  simp only [ratWord,encode,pairWords_length,List.length_cons,List.length_nil]
  omega

theorem round_size (p : ℕ) (z : ℚ) (a : 0 < (round p z:ℝ)) (b : (round p z:ℝ) < 2) :
    (ratWord (round p z)).length ≤ 3*p+11 := by
  apply short (a:=Nat.sqrt (((z*z).num.natAbs <<< (2*p))/(z*z).den)) _ a b
  rw [round,SectionC.SourceRounding.floorSqrt_literal,Rat.divInt_eq_div]
  push_cast
  rfl

def packet (p : ℕ) (x : RPoint) : Word :=
  pairWords (rep p) (pairWords (ratWord (x .u)) (pairWords (ratWord (x .y)) (ratWord (x .h))))

def width (p : ℕ) := (packet 0 start).length + 17*p + 58

theorem tape_size {d : ℕ} (r : AccurateStep d) (m k : ℕ) :
    (packet (m+d) (iterate (m+d) k)).length ≤ width (m+d) := by
  cases k with
  | zero =>
    simp only [iterate,width,packet,pairWords_length,rep,List.length_replicate]
    omega
  | succ k =>
    have g (i) := range (inside r m (k+1)) i
    have z (i) : (ratWord (iterate (m+d) (k+1) i)).length ≤ 3*(m+d)+11 :=
      round_size _ _ (g i).1 (g i).2
    have u := z .u
    have y := z .y
    have h := z .h
    simp only [width,packet,pairWords_length,rep,List.length_replicate]
    omega

def pad (p : ℕ) (a : RPoint) :=
  pairWords (packet p a) (rep (2 * (width p - (packet p a).length)))

theorem pad_size {d : ℕ} (r : AccurateStep d) (m k : ℕ) :
    (pad (m+d) (iterate (m+d) k)).length = 2*width (m+d)+1 := by
  have z := tape_size r m k
  rw [pad,pairWords_length,rep,List.length_replicate]
  omega

variable {I : Type} {w : I → Word} {p : I → ℕ} {a : I → RPoint}

theorem write (t : Len w p) (h : ∀ i, Q w (fun x => a x i)) :
    Fast w (fun x => pad (p x) (a x)) := by
  have f := t.pair ((h .u).pair ((h .y).pair (h .h)))
  have d : Len w (fun x => width (p x)) :=
    ((Len.const (packet 0 start).length).add (t.times 17)).add (Len.const 58)
  have k : Len w (fun x => width (p x) - (packet (p x) (a x)).length) :=
    (d.drop f.len).change (fun x => by simp [packet,rep])
  exact f.pair (k.times 2)

theorem read (h : Fast w (fun x => pad (p x) (a x))) :
    Len w p ∧ ∀ i, Q w (fun x => a x i) := by
  have f := h.call firstWord_polyTime
  simp only [pad,firstWord_pair,packet] at f
  have t := f.call firstWord_polyTime
  have k := f.call secondWord_polyTime
  simp only [firstWord_pair,secondWord_pair] at t k
  refine ⟨t,?_⟩
  have r := k.call firstWord_polyTime
  have u := k.call secondWord_polyTime
  simp only [firstWord_pair,secondWord_pair] at r u
  intro i
  cases i with
  | u => exact r
  | y => exact (u.call firstWord_polyTime).change (fun _ => firstWord_pair _ _)
  | h => exact (u.call secondWord_polyTime).change (fun _ => secondWord_pair _ _)

end
end Bloom.Plan.EmitPlane.Reference
