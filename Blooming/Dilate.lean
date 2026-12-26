import Blooming.DilateSolid

namespace Bloom.Dilate
open Spatial Target
noncomputable section
variable {n : Nat} (z : ℚ) (hz : 0 < z) (d : Solid n)

theorem rotate (w x : V) (t : ℝ) :
    turn w t ((z:ℝ) • x) = (z:ℝ) • turn w t x := by
  simp only [turn,cross_smul,smul_add,smul_smul,mul_comm]

theorem act (i : Fin n) (t : Time) (x : V) :
    (solid z d).action.act i t ((z:ℝ) • x) = (z:ℝ) • d.action.act i t x := by
  change (z:ℝ) • d.pin i + turn (d.hinge i).w t.val ((z:ℝ) • x - (z:ℝ) • d.pin i) =
    (z:ℝ) • (d.pin i + turn (d.hinge i).w t.val (x-d.pin i))
  rw [← smul_sub,rotate,smul_add]

theorem chain (s : Fin n → Time) (l : List (Fin n)) (x : V) :
    (solid z d).action.place s l ((z:ℝ) • x) = (z:ℝ) • d.action.place s l x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (solid z d).action.act i (s i) ((solid z d).action.place s l ((z:ℝ) • x)) = _
    rw [ih,act]
    rfl

include hz

def material (a : d.Point) : (solid z d).Point :=
  ⟨a.face,(z:ℝ) • a.p,(face z hz d _ _).mpr a.mem⟩

theorem material_onto (a : (solid z d).Point) :
    ∃ p, a = material z hz d p := by
  obtain ⟨i,x,h⟩ := a
  obtain ⟨x,rfl⟩ := onto z hz x
  exact ⟨⟨i,x,(face z hz d _ _).mp h⟩,rfl⟩

theorem place (s : Fin n → Time) (a : d.Point) :
    (solid z d).motion.place s (material z hz d a) = (z:ℝ) • d.motion.place s a :=
  chain z d s (d.tree.path a.face) a.p

theorem touch (s : Fin n → Time) (a b : d.Point) :
    (solid z d).motion.Touch s (material z hz d a) (material z hz d b) ↔ d.motion.Touch s a b := by
  rw [Motion.Touch,Motion.Touch,place,place,cancel z hz]

theorem interior (a b : d.Point) :
    (solid z d).interior (material z hz d a) (material z hz d b) ↔ d.interior a b := by
  simp only [Solid.interior,material,inside z hz]

theorem glued {a b : d.Point} (h : d.Glued a b) :
    (solid z d).Glued (material z hz d a) (material z hz d b) := by
  have step {p q : d.Point} (r : d.Shared p q) :
      (solid z d).Shared (material z hz d p) (material z hz d q) :=
    ⟨congrArg (fun v : V => (z:ℝ) • v) r.1,r.2⟩
  induction h with
  | stay => exact .stay _
  | step e _ ih =>
    refine .step ?_ ih
    rcases e with e|e|e
    · exact .inl (congrArg _ e)
    · exact .inr (.inl (step e))
    · exact .inr (.inr (step e))

theorem net (h : d.Net) : (solid z d).Net := by
  apply (solid z d).net_iff.mpr
  intro p q
  obtain ⟨p,rfl⟩ := material_onto z hz d p
  obtain ⟨q,rfl⟩ := material_onto z hz d q
  rw [touch]
  exact fun e => glued z hz d ((h.2 p q).mp e)

theorem contact (s t : Fin n → Time) :
    (∀ p q, (solid z d).motion.Touch s p q → (solid z d).motion.Touch t p q) ↔
    (∀ p q, d.motion.Touch s p q → d.motion.Touch t p q) := by
  constructor
  · exact fun h p q a => (touch z hz d t p q).mp (h _ _ ((touch z hz d s p q).mpr a))
  · intro h p q
    obtain ⟨p,rfl⟩ := material_onto z hz d p
    obtain ⟨q,rfl⟩ := material_onto z hz d q
    rw [touch,touch]
    exact h p q

theorem clear (s : Fin n → Time) : (solid z d).motion.Clear s ↔ d.motion.Clear s := by
  constructor
  · exact fun h p q i e => h _ _ ((interior z hz d p q).mpr i) ((touch z hz d s p q).mpr e)
  · intro h p q
    obtain ⟨p,rfl⟩ := material_onto z hz d p
    obtain ⟨q,rfl⟩ := material_onto z hz d q
    exact fun i e => h p q ((interior z hz d p q).mp i) ((touch z hz d s p q).mp e)

theorem strict : (solid z d).motion.Strict = d.motion.Strict := by
  funext s i
  apply propext
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    contact z hz d _ _

theorem weak : (solid z d).motion.Weak = d.motion.Weak := by
  funext s i
  apply propext
  exact forall_congr' fun _ => clear z hz d _

def drawing (a : Drawing n) : Drawing n where
  solid := solid z a.solid
  packet := packet z a.packet
  vertices := a.vertices.map (point z)
  exactList := exactList z hz _ _ a.exactList
  correct := represents z _ _ a.correct
  promise := ⟨input z hz _ a.promise.1,net z hz _ a.promise.2⟩

theorem legal (a : Drawing n) (m : Search.Mode) :
    Search.legal (drawing z hz a).solid m = Search.legal a.solid m := by
  cases m with
  | strict => exact strict z hz a.solid
  | weak => exact weak z hz a.solid

theorem wins (a : Drawing n) (m : Search.Mode) :
    Wins (drawing z hz a) m ↔ Wins a m := by
  rw [Wins,Wins,legal]

end
end Bloom.Dilate
