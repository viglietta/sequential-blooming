import Blooming.LinearIncidence

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

open SingleCut.Marked (valid)
variable (G : Net m) (a b : Word m)

def price (x y : Word m) := 14 + 2*gateChanges G x y
abbrev Path := Trace (reversal G) (price G)

theorem price_path {x y : Word m} {D d : Nat} (s : Sparse G D)
    (h : Count (reversal G) (fun _ _ => 1) x y d) :
    ∃ c, Path G x y d c ∧ c ≤ (14+4*D)*d := by
  induction h with
  | stay => exact ⟨0,.stay _,by simp⟩
  | @step u v w l e _ ih =>
    obtain ⟨c,p,le⟩ := ih
    have cap : price G u v ≤ 14+4*D := by
      have := Lipschitz G s e
      unfold price
      omega
    refine ⟨_,.step e p,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add cap le

theorem follow (bounds : Bounds (test G a b)) {x y : Word m} {c d : Nat}
    (p : Path G x y d c) (z : Bool) :
    ∃ u, Steps (test G a b) (loop G a b z (plain x)) (loop G a b u (plain y)) c d := by
  induction p generalizing z with
  | stay => exact ⟨z,.stay _⟩
  | @step x y w d c e _ ih =>
    obtain ⟨u,h⟩ := ih (!z)
    have v := lift_step G a b e
    have f : Flip (plain x) (plain y) := by
      rcases v.2.2 with eq|f
      · obtain ⟨_,_,i,r,_⟩ := e
        exact False.elim (r (congrFun eq (pos i)))
      · exact f
    have r := transition G a b bounds v.1 v.2.1 f z
    rw [plain_charge G a b e.2.2] at r
    exact ⟨u,r.trans h⟩

theorem begin_tag (bounds : Bounds (test G a b)) (ha : valid G a) :
    Steps (test G a b) (loop G a b false (start a)) (loop G a b true (plain a)) (2*m+12) 1 := by
  rw [←initial_charge G a b]
  refine transition G a b bounds (valid_start G a b ha) ((valid_plain ..).mpr ha)
    ⟨first m,by simp [start,plain],?_⟩ false
  intro j h
  cases j using Fin.cases with
  | zero => exact False.elim (h rfl)
  | succ => rfl

theorem end_tag (bounds : Bounds (test G a b)) (hb : valid G b) (z : Bool) :
    Steps (test G a b) (loop G a b z (plain b)) (loop G a b (!z) (stop b)) (2*m+12) 1 := by
  rw [←final_charge G a b]
  refine transition G a b bounds ((valid_plain ..).mpr hb) (valid_stop G a b hb)
    ⟨second m,by simp [stop,plain],?_⟩ z
  intro j h
  cases j using Fin.cases with
  | zero => rfl
  | succ k =>
    cases k using Fin.cases with
    | zero => exact False.elim (h rfl)
    | succ => rfl

def entry := loop G a b false (start a)
def exit := loop G a b true (stop b)

theorem endpoints (ha : valid G a) (hb : valid G b) :
    Entry (test G a b) (entry G a b) ∧ Exit (test G a b) (exit G a b) := by
  have g := graph G a b ha hb
  exact ⟨(entry_iff g.bounds _).mpr
    ⟨rfl,imb_encode _,imb_encode _,exact G a b _ _ g.source false,by simp [entry,loop,put,encode,test,start]⟩,
    (exit_iff g.bounds _).mpr
    ⟨rfl,imb_encode _,imb_encode _,exact G a b _ _ g.finish true,by simp [exit,loop,put,encode,test,stop]⟩⟩

theorem route (ha : valid G a) (hb : valid G b) {c d : Nat} (p : Path G a b d c) :
    Steps (test G a b) (entry G a b) (exit G a b) (c+4*m+25-d%2) (d+3-d%2) := by
  have g := graph G a b ha hb
  obtain ⟨z,q⟩ := follow G a b g.bounds p true
  have r := ((begin_tag G a b g.bounds ha).trans q).trans (end_tag G a b g.bounds hb z)
  have par := Logic.parity r.counts.2
  cases z
  · simp only [loop,put,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
      Bool.toNat_false,Bool.toNat_true] at par
    rw [show c+4*m+25-d%2 = 2*m+12+c+(2*m+12) by omega,show d+3-d%2 = 1+d+1 by omega]
    exact r
  · simp only [loop,put,Bool.not_true,Bool.false_eq_true,ite_false,Bool.toNat_false] at par
    rw [show c+4*m+25-d%2 = 2*m+12+c+(2*m+12)+1 by omega,show d+3-d%2 = 1+d+1+1 by omega]
    exact r.trans (switch G a b g.bounds g.finish)

end Bloom.Compact.Linear
