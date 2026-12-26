import Blooming.IntegerBlooming

namespace Bloom.PhysicalAngles
open Spatial AngleFraction
noncomputable section
variable {n : Nat}

def position (d : Solid n) (s : Pose n) (i : Fin n) (r : Time) (p : d.Point) : V :=
  (d.tree.path p.face).foldr (fun j x =>
    let u := if j = i then (if s i then 1-r.val else r.val) else (if s j then 1 else 0)
    atAngle (d.hinge j) u x) p.p

def allowed (d : Solid n) (mode : Search.Mode) (s : Pose n) (i : Fin n) : Prop :=
  match mode with
  | .weak => ∀ r p q, p.face ≠ q.face → d.inside p.face p.p → d.inside q.face q.p →
      position d s i r p ≠ position d s i r q
  | .strict => ∀ a b : Time, a.val ≤ b.val → ∀ p q,
      position d s i b p = position d s i b q → position d s i a p = position d s i a q

private theorem ends {t : ℝ} (ht : 0 < t) : fraction t 0 = 0 ∧ fraction t 1 = 1 := by
  simp [fraction,(Real.arctan_pos.mpr ht).ne']

private def phase (t : ℝ) (closing : Bool) (s : ℝ) :=
  if closing then 1 - fraction t (1-s) else fraction t s

private theorem phase_mono {t : ℝ} (ht : 0 < t) (b : Bool) : StrictMono (phase t b) := by
  cases b
  · exact mono ht
  · intro a c h
    exact sub_lt_sub_left ((mono ht) (sub_lt_sub_left h 1)) 1

private theorem phase_ends {t : ℝ} (ht : 0 < t) (b : Bool) :
    phase t b 0 = 0 ∧ phase t b 1 = 1 := by
  cases b <;> simp [phase,(ends ht).1,(ends ht).2]

private def clockMap {t : ℝ} (ht : 0 < t) (b : Bool) (x : Time) : Time :=
  ⟨phase t b x.val, by
    constructor
    · exact (phase_ends ht b).1.symm.le.trans ((phase_mono ht b).monotone x.property.1)
    · exact ((phase_mono ht b).monotone x.property.2).trans (phase_ends ht b).2.le⟩

private theorem onto {t : ℝ} (ht : 0 < t) (b : Bool) :
    Function.Surjective (clockMap ht b) := by
  intro y
  let v := if b then 1 - parameter t (1-y.val) else parameter t y.val
  have e : phase t b v = y.val := by
    cases b
    · exact fraction_parameter ht y.property.1 y.property.2
    · have h := fraction_parameter ht (sub_nonneg.mpr y.property.2) (sub_le_self 1 y.property.1)
      simp only [v,phase,ite_true,sub_sub_cancel,h]
  have l : 0 ≤ v := (phase_mono ht b).le_iff_le.mp (by rw [(phase_ends ht b).1,e]; exact y.property.1)
  have u : v ≤ 1 := (phase_mono ht b).le_iff_le.mp (by rw [(phase_ends ht b).2,e]; exact y.property.2)
  exact ⟨⟨v,l,u⟩,Subtype.ext e⟩

variable {d : Solid n} (I : d.Input) (s : Pose n) (i : Fin n)
private theorem same (x : Time) (p : d.Point) :
    d.motion.place (time.sweep s i x) p =
    position d s i (clockMap (positive I i) (s i) x) p := by
  change (d.tree.path p.face).foldr
    (fun j y => (d.hinge j).act (time.sweep s i x j).val y) p.p = _
  unfold position
  refine congrArg (fun f : Fin n → V → V => (d.tree.path p.face).foldr f p.p) ?_
  funext j y
  rw [rotation (positive I j)]
  by_cases h : j = i
  · subst j
    cases hs : s i <;> simp [Clock.sweep,hs,time,clockMap,phase]
  · cases hs : s j <;> simp [Clock.sweep,Clock.rest,h,hs,time,(ends (positive I j)).1,(ends (positive I j)).2]

include I in
theorem same_turn (m : Search.Mode) : Search.legal d m s i ↔ allowed d m s i := by
  have eq := same I s i
  have cover := onto (positive I i) (s i)
  have order (a b : Time) :
      (clockMap (positive I i) (s i) a).val ≤ (clockMap (positive I i) (s i) b).val ↔
      a.val ≤ b.val := (phase_mono (positive I i) (s i)).le_iff_le
  cases m
  · constructor
    · intro legal a b le p q hit
      obtain ⟨x,rfl⟩ := cover a
      obtain ⟨y,rfl⟩ := cover b
      rw [← eq,← eq] at hit ⊢
      exact legal x y ((order x y).mp le) p q hit
    · intro legal x y le p q hit
      change d.motion.place (time.sweep s i y) p = d.motion.place (time.sweep s i y) q at hit
      change d.motion.place (time.sweep s i x) p = d.motion.place (time.sweep s i x) q
      rw [eq,eq] at hit ⊢
      exact legal _ _ ((order x y).mpr le) p q hit
  · constructor
    · intro legal r p q ne hp hq hit
      obtain ⟨x,rfl⟩ := cover r
      rw [← eq,← eq] at hit
      exact legal x p q ⟨ne,hp,hq⟩ hit
    · intro legal x p q inside hit
      change d.motion.place (time.sweep s i x) p = d.motion.place (time.sweep s i x) q at hit
      rw [eq,eq] at hit
      exact legal _ p q inside.1 inside.2.1 inside.2.2 hit

theorem same_answer (a : Target.Drawing n) (m : Search.Mode) :
    Target.Wins a m ↔ Motion.Success (allowed a.solid m) := by
  have eq : Search.legal a.solid m = allowed a.solid m :=
    funext fun x => funext fun j => propext (same_turn a.promise.1 x j m)
  unfold Target.Wins
  rw [eq]

def onePass (d : Solid n) (m : Search.Mode) :=
  Motion.Success (fun s i => s i = false ∧ allowed d m s i)

theorem obstruction :
    ∃ h, ∃ a : Angular.Supplied h, Dilate.integerVertices a.drawing ∧
      h+1 = 71 ∧ a.drawing.vertices.length = 138 ∧
      a.sequence.length = 71 ∧ a.optimal ∧
      ∀ m, ¬ Motion.Success (allowed a.drawing.solid m) ∧ ¬ onePass a.drawing.solid m := by
  obtain ⟨a,grid,opt,_,faces,vertices,steps,_,_,_,_,blocked⟩ :=
    Compact.Example.integer_71_no_pause_impossible
  refine ⟨_,a,grid,faces,vertices,steps,opt,fun m => ?_⟩
  have no := mt (same_answer a.drawing m).mpr (blocked m)
  refine ⟨no,fun path => no ?_⟩
  unfold onePass Motion.Success at path
  exact liftWalk (fun _ _ e => by obtain ⟨j,h,_,ok⟩ := e; exact ⟨j,h,ok⟩) path

end
end Bloom.PhysicalAngles
