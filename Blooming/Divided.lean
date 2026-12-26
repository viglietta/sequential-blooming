import Blooming.Reference

namespace Bloom.Cert
noncomputable section
namespace Fixed

def nz (p : Fixed) := (p.ok && (p.val.positive || p.neg.val.positive))
def check (p : Fixed) (q : Bool) : Fixed := ⟨p.val,p.ok && q⟩

theorem nonzero {p : Fixed} {x : ℝ} (e : p.Holds x) (h : p.nz = true) : x ≠ 0 := by
  obtain ⟨k,r⟩ := Bool.and_eq_true _ _ |>.mp h
  rcases Bool.or_eq_true _ _ |>.mp r with a|a
  · exact (e.pos k a).ne'
  · exact (neg_pos.mp (e.neg.pos k a)).ne

theorem marked {p : Fixed} {x : ℝ} {q : Bool} (e : p.Holds x) : (p.check q).Holds x :=
  fun h => e (Bool.and_eq_true _ _ |>.mp h).1

end Fixed

namespace Expr
variable {I : Type} [DecidableEq I]
def slope (b : I → Box) (i : I) : Expr I → Fixed
  | .input j => .integer (if j = i then 1 else 0)
  | .integer _ => .integer 0
  | .neg a => (slope b i a).neg
  | .add a c => (slope b i a).add (slope b i c)
  | .sub a c => (slope b i a).sub (slope b i c)
  | .mul a c => ((slope b i a).mul (box b c)).add ((box b a).mul (slope b i c))
  | .div a c =>
    let r := (box b c).inv
    (((slope b i a).sub (((box b a).mul r).mul (slope b i c))).mul r).check (box b c).nz
  | .sqrt a =>
    let r := (box b a).sqrt
    ((slope b i a).mul (r.add r).inv).check (positive b a)

variable {b : I → Box} {x y : I → ℝ} {i : I}
local notation "E" => eval realRoot

theorem divided (f : Expr I) (hx : Brackets b x) (hy : Brackets b y)
    (same : ∀ j, j ≠ i → x j = y j) (ok : (slope b i f).ok = true) :
    ∃ d : ℝ, (slope b i f).Holds d ∧ E x f - E y f = d * (x i-y i) := by
  induction f with
  | input j =>
    refine ⟨((if j = i then 1 else 0 : Int) : ℝ),Fixed.holds_integer _,?_⟩
    by_cases eq : j = i
    · simp [eval,eq]
    · simp [eval,eq,same j eq]
  | integer n => exact ⟨((0:Int):ℝ),Fixed.holds_integer _,by simp [eval]⟩
  | neg a ih =>
    obtain ⟨d,h,e⟩ := ih ok
    exact ⟨_,h.neg,by simp only [eval];linarith⟩
  | add a c ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
    obtain ⟨d,h,e⟩ := ih l
    obtain ⟨g,k,z⟩ := jh r
    exact ⟨_,h.add k,by simp only [eval];linarith⟩
  | sub a c ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
    obtain ⟨d,h,e⟩ := ih l
    obtain ⟨g,k,z⟩ := jh r
    exact ⟨_,h.sub k,by simp only [eval];linarith⟩
  | mul a c ih jh =>
    change ((slope b i a).ok && (box b c).ok && ((box b a).ok && (slope b i c).ok)) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨d,h,e⟩ := ih ok.1.1
    obtain ⟨g,k,z⟩ := jh ok.2.2
    refine ⟨_,(h.mul (sound realRoot hx c)).add ((sound realRoot hy a).mul k),?_⟩
    simp only [eval]
    linear_combination E x c * e + E y a * z
  | div a c ih jh =>
    let r := (box b c).inv
    change (((slope b i a).ok && ((box b a).ok && r.ok && (slope b i c).ok)) &&
      r.ok && (box b c).nz) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨d,h,e⟩ := ih ok.1.1.1
    obtain ⟨g,k,z⟩ := jh ok.1.1.2.2
    have p := sound realRoot hx c
    have q := sound realRoot hy c
    have u := Fixed.nonzero p ok.2
    have v := Fixed.nonzero q ok.2
    refine ⟨_,Fixed.marked ((h.sub (((sound realRoot hy a).mul q.inv).mul k)).mul p.inv),?_⟩
    simp only [eval]
    field_simp
    linear_combination E y c * e - E y a * z
  | sqrt a ih =>
    change ((slope b i a).ok && _ && positive b a) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨d,h,e⟩ := ih ok.1.1
    have l := pos realRoot hx ok.2
    have u := pos realRoot hy ok.2
    refine ⟨_,Fixed.marked (h.mul (((sound realRoot hx a).sqrt realRoot).add
      ((sound realRoot hy a).sqrt realRoot)).inv),?_⟩
    change Real.sqrt (E x a) - Real.sqrt (E y a) =
      d*(Real.sqrt (E x a)+Real.sqrt (E y a))⁻¹*(x i-y i)
    have ne : Real.sqrt (E x a)+Real.sqrt (E y a) ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt l.le, Real.sq_sqrt u.le]

end Expr
end
end Bloom.Cert
