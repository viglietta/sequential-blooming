import Blooming.UniformSignLocal

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

open SectionF.RegisteredListFold (encodeList)

variable {X Y : Type} {w : X → Word} {v : Y → Word}
    {x y : X → K} {l : X → List ℚ}

def Short (w : X → Word) (x : X → K) :=
  ∃ p, PolynomialBound p ∧ ∀ a, (x a).height ≤ p (w a).length

theorem Scalar.short (h : Scalar w x l) : Short w x := by
  obtain ⟨p,hp,e⟩ := h.compact
  exact ⟨p,hp,fun a => (e a).2.1⟩

theorem power_up {m n : Nat} (c k : Nat) (h : m ≤ n) : powerBound c k m ≤ powerBound c k n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem Short.via (h : Short w x) (f : Y → X) (q : Fast v (fun a => w (f a))) :
    Short v (fun a => x (f a)) := by
  obtain ⟨_,⟨c,k,hp⟩,e⟩ := h
  obtain ⟨r,t,g⟩ := q
  obtain ⟨d,j,b⟩ := polyTime_output_length t
  refine ⟨_,(PolynomialBound.power c k).comp (.power d j),fun a =>
    (e (f a)).trans ((hp _).trans (power_up c k ?_))⟩
  dsimp only at g
  rw [←g]
  exact b _

theorem at_end (x : K) (l : List Port) (p : Port) :
    point x (l ++ [p]) = point (childK x p) l := by
  induction l with
  | nil => rfl
  | cons q l ih => exact congrArg (childK · q) ih

theorem locate_input (x : K) {q : ℚ} (m : q ∈ x.inputs) :
    ∃ p, p.length ≤ x.height ∧ value (point x p) = q := by
  induction x with
  | rat t | root t =>
    exact ⟨[],Nat.zero_le _,(List.mem_singleton.mp m).symm⟩
  | inv x ih =>
    obtain ⟨p,h,e⟩ := ih m
    exact ⟨p ++ [.a],by simp [K.height,h],by rw [at_end];exact e⟩
  | add x y u v | sub x y u v | mul x y u v =>
    rcases List.mem_append.mp m with h|h
    · obtain ⟨p,b,e⟩ := u h
      exact ⟨p ++ [.a],by simp [K.height,b],by rw [at_end];exact e⟩
    · obtain ⟨p,b,e⟩ := v h
      exact ⟨p ++ [.b],by simp [K.height,b],by rw [at_end];exact e⟩

theorem dictionary_size (l : List ℚ) :
    l.length ≤ (encodeList (l.map Binary.rational)).length ∧
    ∀ q ∈ l, (Binary.rational q).length ≤ (encodeList (l.map Binary.rational)).length := by
  induction l with
  | nil => exact ⟨Nat.zero_le _,fun _ h => by contradiction⟩
  | cons a l ih =>
    simp only [List.map_cons,encodeList,pairWords_length,List.length_cons]
    constructor
    · omega
    intro q h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := ih.2 q h
    omega

theorem width {q : ℚ} {n : Nat} (h : (Binary.rational q).length ≤ n) : Narrow n q := by
  simp only [Binary.rational,List.length_cons,List.length_append,Binary.natural_length] at h
  exact ⟨lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega)),
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem Scalar.of_short (h : Local w x) (d : Dictionary w l)
    (cover : ∀ a, (x a).roots ⊆ l a) (s : Short w x) : Scalar w x l := by
  refine ⟨h,d,cover,?_⟩
  obtain ⟨p,hp,f⟩ := s
  obtain ⟨r,hr,er⟩ := h
  obtain ⟨u,hu,eu⟩ := d
  obtain ⟨a,b,e⟩ := polyTime_output_length hr
  obtain ⟨c,k,g⟩ := polyTime_output_length hu
  have z := PolynomialBound.constant
  have v := (PolynomialBound.power a b).comp
    ((((z 2).mul .identity).add (z 1)).add ((z 2).mul hp))
  refine ⟨_,(((v.add (.power c k)).add hp).add (z 1)),?_⟩
  intro t
  have j := g (w t)
  rw [eu] at j
  dsimp only at j
  have y := dictionary_size (l t)
  have h := f t
  dsimp only
  refine ⟨by omega,by omega,by omega,?_⟩
  intro q m
  apply width
  rcases List.mem_append.mp m with m|m
  · obtain ⟨p',len,eq⟩ := locate_input _ m
    have ee := e (key w (t,p'))
    rw [er] at ee
    simp only [key,token,pairWords_length,route_size,eq] at ee
    have m0 := power_up a b (show 2*(w t).length+1+2*p'.length ≤
      2*(w t).length+1+2*p (w t).length by omega)
    omega
  · have := y.2 q m
    omega

theorem Local.via (h : Local w x) (f : Y → X) (q : Fast v (fun a => w (f a))) :
    Local v (fun a => x (f a)) := by
  have a := Fast.self (key v)
  exact Fast.via h (fun z : Y × List Port => (f z.1,z.2)) ((q.via Prod.fst (first a)).pair (second a))

theorem Scalar.via (h : Scalar w x l) (f : Y → X) (q : Fast v (fun a => w (f a))) :
    Scalar v (fun a => x (f a)) (fun a => l (f a)) :=
  of_short (h.localK.via f q) (Fast.via h.dict f q) (fun a => h.cover (f a)) (h.short.via f q)

end Bloom.Search.RealSpace.Radical.Uniform
