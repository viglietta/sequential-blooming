import Blooming.RealizeCuts

namespace Bloom.Realize
noncomputable section
open PhysicalTest (tower Point)
open Cert.Ref
open Cert.Ref.Panel (eval pt W delta relative)
open Spatial (V turn)
open Trace (Flag)

def arm (v : Point) := pt v Tangent.edge
def betaTurn (v : Point) := eval v h
def fullTurn (v : Point) := eval v Kc
def smallTurn (v : Point) := eval v stop * fullTurn v
def reachTurn (v : Point) (k : Fin 5) := refTime v (tower k).setting .c * fullTurn v

def Reaches (v : Point) (k : Fin 5) (a b : ℝ) :=
  ∀ p, turn (arm v) (a * betaTurn v) (turn (arm v) (b * smallTurn v) p) =
    turn (arm v) (reachTurn v k) p

theorem inv_turn (e : V) (s : ℝ) (p : V) : turn e s (turn e (-s) p) = p := by
  simpa [Spatial.Hinge.act] using (Spatial.Hinge.mk 0 e).undo s p

theorem closed (v : Point) {k : Fin 5} (e : k = 0 ∨ k = 1) :
    Reaches v k 0 0 := by
  have z : reachTurn v k = 0 := by
    rcases e with rfl|rfl <;> exact zero_mul _
  intro p
  simp [z]

variable {v : Point} (box : Cert.Brackets bounds v)
include box

theorem mid : Reaches v 2 1 0 := by
  have h : reachTurn v 2 = betaTurn v :=
    div_mul_cancel₀ _ (Panel.Kpos box).ne'
  intro p
  simp [h]

theorem full : Reaches v 3 1 1 := by
  have h : reachTurn v 3 = fullTurn v := by
    change ((1:Int):ℝ)*fullTurn v = fullTurn v
    rw [Int.cast_one,one_mul]
  intro p
  rw [h,one_mul,one_mul]
  have e := Panel.stopped box p
  rw [Panel.W_c box,Spatial.turn_scale] at e
  change turn _ _ (turn _ (eval v stop * eval v Kc) p) = _
  unfold arm
  rw [e]
  exact inv_turn ..

theorem bounds24 : 0 < smallTurn v ∧ smallTurn v < reachTurn v 4 ∧
    reachTurn v 4 < betaTurn v := by
  have c : reachTurn v 4 = (24/100)*fullTurn v := by
    change (((24:Int):ℝ)/((100:Int):ℝ))*_ = _
    norm_num
  have e : eval v beta * fullTurn v = betaTurn v := div_mul_cancel₀ _ (Panel.Kpos box).ne'
  obtain ⟨a,b,f,_⟩ := fractions Cert.realRoot box
  have p := Panel.Kpos box
  have g : eval v stop < 24/100 := b
  have q : 24/100 < eval v beta := f
  rw [c,←e]
  exact ⟨mul_pos a p,mul_lt_mul_of_pos_right g p,mul_lt_mul_of_pos_right q p⟩

theorem intermediate {t : ℝ} (l : 0 ≤ t) (u : t < reachTurn v 4) :
    ∃ r : Spatial.Time, ∀ p, turn (arm v) (r.val * betaTurn v) (turn (arm v) t p) =
      turn (arm v) (reachTurn v 4) p := by
  have a := bounds24 box
  have p : 0 < reachTurn v 4 := a.1.trans a.2.1
  have h : 0 < betaTurn v := p.trans a.2.2
  have v1 := mul_nonneg p.le l
  have m : 1 ≤ 1+reachTurn v 4*t := le_add_of_nonneg_right v1
  have d := zero_lt_one.trans_le m
  let w := (reachTurn v 4-t)/(1+reachTurn v 4*t)
  have e : 0 < w := div_pos (sub_pos.mpr u) d
  have b : w < betaTurn v :=
    lt_of_le_of_lt ((div_le_self (sub_nonneg.mpr u.le) m).trans (sub_le_self _ l)) a.2.2
  refine ⟨⟨w / betaTurn v,(div_pos e h).le,((div_lt_one h).mpr b).le⟩,fun x => ?_⟩
  change turn (arm v) (w/betaTurn v*betaTurn v) (turn _ _ _) = _
  rw [div_mul_cancel₀ _ h.ne']
  have g : 1 + reachTurn v 4 * w ≠ 0 := by positivity
  have m : (reachTurn v 4 - w)/(1+reachTurn v 4*w) = t := by
    rw [div_eq_iff g]
    unfold w
    field_simp
    ring
  have k := Spatial.compose (Panel.unitE v) x (reachTurn v 4) w g
  rw [m] at k
  exact (congrArg (turn (arm v) w) k).trans (inv_turn ..)

end
end Bloom.Realize
