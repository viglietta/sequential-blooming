import Blooming.AngularSmallSenseJump
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}

def response (c : ℚ) (v : Fixed) (p : Probe) (f : Fin (size v) → ℝ) (r d : ℝ) :=
  total (List.finRange (size v)) (fun i => jump (ridge c p ⟨v,i⟩) r d * f i)

def fractions (v : Fixed) (b : Bits v) (i : Fin (size v)) := channel b (slotAt (register v) i)

theorem responds (c : ℚ) (v : Fixed) (p : Probe) (b : Bits v) (r d : ℝ)
    (a : Site v → ℝ) (e : ∀ i, jump (ridge c p ⟨v,i⟩) r d =
      Scale.eps (step c v) * a (atSite ⟨v,i⟩)) :
    response c v p (fractions v b) r d =
      Scale.eps (step c v) * total (slots (register v)) (fun s => a s * channel b s) := by
  rw [← indexed]
  unfold response fractions
  simp only [e,mul_assoc]
  rw [total_mul]
  rfl

theorem ordinary_left (c : ℚ) (v : Fixed) (t : Triangle p) (b : Bits v) :
    response c v p (fractions v b) (p .px) (p .py) - lowCap c v =
    Scale.eps (step c v) * (Reading.ideal (register v) .ordinary b).left := by
  have h := responds c v p b (p .px) (p .py) (left (register v))
    (fun i => by rw [(jumps c t ⟨v,i⟩).1,(prices v p i).1])
  rw [h,sub_eq_add_neg,base_low,← mul_add,← add_sub_assoc,channel_left]
  simp only [Reading.ideal,Reading.fraction,Reading.lo]
  push_cast
  ring

theorem ordinary_right (c : ℚ) (v : Fixed) (t : Triangle p) (b : Bits v) :
    response c v p (fractions v b) (p .rx) (p .ry) - highCap c v =
    Scale.eps (step c v) * (Reading.ideal (register v) .ordinary b).right := by
  have h := responds c v p b (p .rx) (p .ry) (middle (register v))
    (fun i => by rw [(jumps c t ⟨v,i⟩).2.1,(prices v p i).2.2])
  rw [h,sub_eq_add_neg,base_mid,← mul_add,channel_middle]
  simp [Reading.ideal,Reading.fraction]

theorem ordinary_top (c : ℚ) (v : Fixed) (t : Triangle p) (b : Bits v) :
    response c v p (fractions v b) (p .tx) (p .ty) + Scale.eps (step c v) * top₀ (register v) =
    Scale.eps (step c v) * Reading.upper (register v) b := by
  have h := responds c v p b (p .tx) (p .ty) (top (register v))
    (fun i => by rw [(jumps c t ⟨v,i⟩).2.2,(prices v p i).2.1])
  rw [h,← mul_add,channel_top]
  rfl

theorem entry_left (c : ℚ) (v : Fixed) (t : Triangle p) (b : Bits v) :
    response c v p (fractions v b) (p .px) (p .py) - lowCap c v -
      Scale.eps (step c v) * Scale.leftDrop (register v) =
    Scale.eps (step c v) * (Reading.ideal (register v) .entry b).left := by
  rw [ordinary_left c v t b]
  simp only [Reading.ideal,Reading.lo,Reading.fraction,Scale.leftDrop]
  push_cast
  ring

end
end Bloom.Angular.Sense
