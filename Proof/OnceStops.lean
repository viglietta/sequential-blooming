import ZeroLists

namespace Bloom.Results
open Spatial Spatial.Solid
open Search (Mode legal)
noncomputable section

variable {n : Nat} {d : Solid n} {m : Mode} {x y : Pose n} {i : Fin n} {l k : Nat}
  {L : Pose n → Fin n → Prop}

private def rank (x : Pose n) := finished (time.rest x)

private theorem rank_folded (n : Nat) : rank (folded n) = 0 := by
  simp [rank,finished,bit,Clock.rest,folded,start_ne_finish]

private theorem rank_flat (n : Nat) : rank (flat n) = n := by
  simp [rank,finished,bit,Clock.rest,flat]

private theorem rank_toggle (x : Pose n) (i : Fin n) :
    (x i = false → rank (toggle x i) = rank x + 1) ∧
    (x i = true → rank x = rank (toggle x i) + 1) := by
  have change : SingleChange (time.rest x) (time.rest (toggle x i)) i := by
    constructor
    · cases e : x i <;> simp [Clock.rest,toggle,e,start_ne_finish,start_ne_finish.symm]
    · intro j ne; simp [Clock.rest,toggle,ne]
  have h := ledger change
  unfold rank
  constructor
  · intro e
    simpa [bit,Clock.rest,toggle,e,start_ne_finish] using h
  · intro e
    simpa [bit,Clock.rest,toggle,e,start_ne_finish] using h.symm

private theorem once_rank (h : Count (Motion.Arc (Once.only L)) (fun _ _ => 1) x y l) :
    rank y = rank x + l := by
  induction h with
  | stay => simp
  | @step a b c l e _ ih =>
    obtain ⟨i,rfl,opens,_⟩ := e
    rw [ih,(rank_toggle a i).1 opens,Nat.add_assoc]

private theorem full_rank (h : Count (Motion.Arc L) (fun _ _ => 1) x y l) :
    rank y ≤ rank x + l ∧ (rank y = rank x + l → Walk (Motion.Arc (Once.only L)) x y) := by
  induction h with
  | stay => exact ⟨le_rfl,fun _ => .stay _⟩
  | @step a b c l e _ ih =>
    obtain ⟨i,rfl,h⟩ := e
    cases bit : a i with
    | false =>
      have gain := (rank_toggle a i).1 bit
      refine ⟨by omega,fun tight => .step ⟨i,rfl,bit,h⟩ (ih.2 ?_)⟩
      omega
    | true =>
      have loss := (rank_toggle a i).2 bit
      exact ⟨by omega,fun tight => by omega⟩

private theorem full_rank_gap (h : Count (Motion.Arc L) (fun _ _ => 1) x y l) :
    rank y + 1 ≠ rank x + l := by
  induction h with
  | stay => omega
  | @step a b c l e tail ih =>
    obtain ⟨i,rfl,_⟩ := e
    cases bit : a i with
    | false =>
      have gain := (rank_toggle a i).1 bit
      omega
    | true =>
      have loss := (rank_toggle a i).2 bit
      have cap := (full_rank tail).1
      omega

theorem no_spare_full_turn (h : uninterrupted d m l) : l ≠ n+1 := by
  have gap := full_rank_gap h
  rw [rank_flat,rank_folded,Nat.zero_add] at gap
  exact Ne.symm gap

theorem once_iff_full (d : Solid n) (m : Mode) :
    Motion.Success (Once.only (legal d m)) ↔ uninterrupted d m n := by
  constructor
  · intro w
    obtain ⟨l,p⟩ := Walk.count w (fun _ _ => 1)
    have h := once_rank p
    rw [rank_flat,rank_folded,Nat.zero_add] at h
    subst l
    exact p.lift (fun ⟨i,eq,_,ok⟩ => ⟨i,eq,ok⟩)
  · intro p
    apply (full_rank p).2
    rw [rank_flat,rank_folded,Nat.zero_add]

theorem once_iff_minimal_moves (d : Solid n) (m : Mode) :
    Motion.Success (Once.only (legal d m)) ↔ ∃ k, sequentialUnder d m n k := by
  rw [once_iff_full]
  constructor
  · exact fun p => ⟨0,p.expand⟩
  · rintro ⟨k,p⟩
    have cap := p.bound
    have hk : k = 0 := by omega
    subst k
    obtain ⟨r,hr,q⟩ := p.coalesce
    have low := q.expand.bound
    exact (show r = n by omega) ▸ q

theorem once_iff_zero (b : Target.Drawing n) (m : Mode) :
    Once.Wins b m ↔ sequentialUnder b.solid m n 0 := by
  constructor
  · exact fun p => ((once_iff_full b.solid m).mp p).expand
  · exact fun p => (once_iff_minimal_moves b.solid m).mpr ⟨0,p⟩

theorem once_iff_physical (b : Target.Drawing n) (m : Mode) :
    sequentialUnder b.solid m n 0 ↔ Once.Physical b m :=
  (once_iff_zero b m).symm.trans (Once.physical b m)

def shortestUnder (d : Solid n) (m : Mode) (l k : Nat) : Prop :=
  sequentialUnder d m l k ∧ ∀ r z, sequentialUnder d m r z → l ≤ r

theorem strict_optimum (opt : oneInterruptionIsOptimal d)
    (p : d.Segments (time.rest (folded n)) (time.rest (flat n)) (n+1)) :
    sequentialUnder d .strict (n+1) 1 := by
  obtain ⟨k,h⟩ := sequentialUnder_strict.mpr p
  exact (opt.2.1 _ _ h.weak).2 rfl ▸ h

theorem shortest_exact (opt : oneInterruptionIsOptimal d)
    (p : d.Segments (time.rest (folded n)) (time.rest (flat n)) (n+1)) (m : Mode) (l k : Nat) :
    shortestUnder d m l k ↔ l = n+1 ∧ k = 1 := by
  have witness : sequentialUnder d m (n+1) 1 := by
    cases m
    · exact strict_optimum opt p
    · exact sequentialUnder_weak.mpr opt.1
  constructor
  · rintro ⟨path,least⟩
    obtain ⟨lower,eq⟩ := opt.2.1 _ _ path.weak
    have len := le_antisymm (least _ _ witness) lower
    exact ⟨len,eq len⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨witness,fun _ _ h => (opt.2.1 _ _ h.weak).1⟩

theorem uninterrupted_lower (opt : oneInterruptionIsOptimal d) (p : sequentialUnder d m l 0) :
    n+2 ≤ l := by
  obtain ⟨r,hr,q⟩ := p.coalesce
  exact (opt.2.2 m r q).trans hr

def suppliedShortest (b : Angular.Supplied n) (m : Mode) : Prop :=
  ∀ l k, sequentialUnder b.drawing.solid m l k → b.sequence.length ≤ l

theorem strict_supplied_iff (b : Angular.Supplied n) :
    suppliedShortest b .strict ↔ b.optimal := by
  constructor
  · intro h l p
    obtain ⟨k,path⟩ := sequentialUnder_strict.mpr p
    exact h l k path
  · exact fun opt l k p => opt l (sequentialUnder_strict.mp ⟨k,p⟩)

theorem shortest_supplied {b : Angular.Supplied n}
    (opt : oneInterruptionIsOptimal b.drawing.solid) (m : Mode) : suppliedShortest b m := by
  intro l k p
  rw [(one_pause b.interior b.valid.paused).2]
  exact (opt.2.1 _ _ p.weak).1

theorem supplied_gap {b : Angular.Supplied n} (opt : suppliedShortest b m)
    (p : sequentialUnder b.drawing.solid m l 0) : b.sequence.length < l := by
  obtain ⟨r,hr,q⟩ := p.coalesce
  have ne := no_spare_full_turn q
  rw [← (one_pause b.interior b.valid.paused).2] at ne
  exact lt_of_lt_of_le (lt_of_le_of_ne (opt r 0 q.expand) ne.symm) hr

theorem supplied_full_extra (b : Angular.Supplied n) (m : Mode) (opt : suppliedShortest b m) :
    (∃ l, b.sequence.length < l ∧ uninterrupted b.drawing.solid m l) ↔ Target.Wins b.drawing m := by
  constructor
  · exact fun ⟨_,_,p⟩ => p.walk
  · intro win
    obtain ⟨l,p⟩ := (zero_iff_full b.drawing.solid m).mp ((zero_iff_wins b.drawing m).mpr win)
    exact ⟨l,supplied_gap opt p.expand,p⟩

end
end Bloom.Results
