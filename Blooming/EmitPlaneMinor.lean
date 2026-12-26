import Blooming.EmitPlaneForms
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {s : Table} {i : Key} {r : Form}
@[simp] theorem kept (s : Table) (i j : Key) (r : Form) (h : j ≠ i) :
    change s i r j = s j := ite_eq_right h
@[simp] theorem new (s : Table) (i : Key) (r : Form) :
    change s i r i = r := ite_eq_left rfl

theorem minor3 {x y z : Key} (h : [x,y,z].Nodup)
    (u : Allow [x,y,z] s i r) :
    Same (d3 (s x) (s y) (s z))
      (d3 (change s i r x) (change s i r y) (change s i r z)) := by
  simp at h
  by_cases hx : x = i
  · subst i
    have ey : y ≠ x := by grind
    have ez : z ≠ x := by grind
    simp only [new,kept _ _ _ _ ey,kept _ _ _ _ ez]
    apply u (co30 (s y) (s z))
    intro j m ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> first | contradiction | simp [co30]
  by_cases hy : y = i
  · subst i
    have ex : x ≠ y := by grind
    have ez : z ≠ y := by grind
    simp only [new,kept _ _ _ _ ex,kept _ _ _ _ ez]
    apply u (co31 (s x) (s z))
    intro j m ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> first | contradiction | simp [co31]
  by_cases hz : z = i
  · subst i
    have ex : x ≠ z := by grind
    have ey : y ≠ z := by grind
    simp only [new,kept _ _ _ _ ex,kept _ _ _ _ ey]
    apply u (co32 (s x) (s y))
    intro j m ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> first | contradiction | simp [co32]
  simp only [kept _ _ _ _ hx,kept _ _ _ _ hy,kept _ _ _ _ hz]
  exact same _

theorem minor4 {x y z t : Key} (h : [x,y,z,t].Nodup)
    (u : Allow [x,y,z,t] s i r) :
    Same (d4 (s x) (s y) (s z) (s t))
      (d4 (change s i r x) (change s i r y) (change s i r z) (change s i r t)) := by
  simp at h
  by_cases hx : x = i
  · subst i
    have ey : y ≠ x := by grind
    have ez : z ≠ x := by grind
    have et : t ≠ x := by grind
    simp only [new,kept _ _ _ _ ey,kept _ _ _ _ ez,kept _ _ _ _ et]
    apply u (co40 (s y) (s z) (s t))
    intro j m ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> first | contradiction | simp [co40]
  by_cases hy : y = i
  · subst i
    have ex : x ≠ y := by grind
    have ez : z ≠ y := by grind
    have et : t ≠ y := by grind
    simp only [new,kept _ _ _ _ ex,kept _ _ _ _ ez,kept _ _ _ _ et]
    apply u (co41 (s x) (s z) (s t))
    intro j m ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> first | contradiction | simp [co41]
  by_cases hz : z = i
  · subst i
    have ex : x ≠ z := by grind
    have ey : y ≠ z := by grind
    have et : t ≠ z := by grind
    simp only [new,kept _ _ _ _ ex,kept _ _ _ _ ey,kept _ _ _ _ et]
    apply u (co42 (s x) (s y) (s t))
    intro j m ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> first | contradiction | simp [co42]
  by_cases ht : t = i
  · subst i
    have ex : x ≠ t := by grind
    have ey : y ≠ t := by grind
    have ez : z ≠ t := by grind
    simp only [new,kept _ _ _ _ ex,kept _ _ _ _ ey,kept _ _ _ _ ez]
    apply u (co43 (s x) (s y) (s z))
    intro j m ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> first | contradiction | simp [co43]
  simp only [kept _ _ _ _ hx,kept _ _ _ _ hy,kept _ _ _ _ hz,kept _ _ _ _ ht]
  exact same _

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static
