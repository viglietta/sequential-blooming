import Blooming.CompactSpare

namespace Bloom.Compact
open Logic Spatial Target
open SingleCut.Marked (valid)
variable {m : Nat} (G : Net m) (a b : Word m)

def hinges := N (test G a b) + 16

theorem hinge_count : hinges G a b = 10*m + 4*G.length + 32 := by
  rw [hinges,data_count]

theorem face_count : hinges G a b + 1 = 10*m + 4*G.length + 33 := by
  rw [hinge_count]

theorem no_edge : ¬ adjacent G a b (start a) (stop b) := by
  rintro ⟨_,_,e|⟨i,_,stay⟩⟩
  · exact ne a b e.symm
  have u : first m = i := by
    by_cases h : first m = i
    · exact h
    have bad : true = false := stay (first m) h
    contradiction
  have v : false = true := stay (second m) (by rw [← u]; simp [first,second])
  contradiction

theorem no_shortcut {x y : Node m} {k : ℕ} (u : x = start a) (v : y = stop b)
    (c : Count (adjacent G a b) (fun _ _ => 1) x y k) : 2 ≤ k := by
  have separate : x ≠ y := by rw [u,v]; exact Ne.symm (ne a b)
  have no : ¬ adjacent G a b x y := by rw [u,v]; exact no_edge G a b
  clear u v
  cases c with
  | stay => exact (separate rfl).elim
  | step e tail =>
    cases tail with
    | stay => exact False.elim (no e)
    | step => omega

theorem no_straight (ha : valid G a) (hb : valid G b)
    (d : Solid (hinges G a b)) (block : Barriers (test G a b) d.motion)
    (coord : Fin (hinges G a b)) (sel : ∀ s, (block.view s).bits.z = s coord) :
    ¬d.Straight (folded _) (flat _) (hinges G a b) := by
  intro p
  obtain ⟨k,path,c⟩ := Signed.count_full coord p d.safe
  have eq : fee coord = Trace.meter block.view Logic.toll := by
    funext x y
    simp [fee,Trace.meter,toll,sel]
  rw [eq] at path
  obtain ⟨l,q,le⟩ := block.turns (graph G a b ha hb) path
  have min := no_shortcut G a b rfl rfl q
  simp [folded,flat] at c
  omega

theorem shortest (ha : valid G a) (hb : valid G b)
    (d : Solid (hinges G a b))
    (rates : Reading.Rates) (q : Route.Sites (test G a b) → ℝ)
    (h : Reading.Evidence (test G a b) rates d.motion.Weak q)
    {i : Fin (hinges G a b)} {u : Time} {k : ℕ} (hu : 0 < u.val ∧ u.val < 1)
    (p : d.Paused i u (time.rest (folded _)) (time.rest (flat _)) k) :
    d.Net ∧ k = 10*m + 4*G.length + 33 ∧
      ∀ l, d.Segments (time.rest (folded _)) (time.rest (flat _)) l → k ≤ l := by
  have ns := no_straight G a b ha hb d (Reading.barriers (graph G a b ha hb).bounds h)
    (Pattern.coord (test G a b) .z) (Pattern.read_z _)
  obtain ⟨net,e,_,minimal⟩ := Solid.optimal_pause hu p ns
  exact ⟨net,e.trans (face_count G a b),minimal⟩

end Bloom.Compact
