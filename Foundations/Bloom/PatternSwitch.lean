import Bloom.PatternRegister

namespace Bloom.Pattern
open Logic (Test State N Flip Change)
open Trace (Flag View)
variable {m : Nat} {A : Type}

theorem value_ext {x y : State m A} (h : ∀ i, value x i = value y i) : x = y :=
  congrArg assemble (funext h)

theorem change_iff (x y : State m A) : Change x y ↔ Flip (value x) (value y) := by
  constructor
  · rintro (⟨z,u,v,i,p,q⟩|⟨z,u,v,i,p,q⟩|⟨z,u,v,i,p,q⟩|⟨p,u,v,w⟩)
    · refine ⟨.X i,p,?_⟩
      intro j ne
      cases j <;> simp [value,z,u,v] <;> exact q _ (by simpa using ne)
    · refine ⟨.Y i,p,?_⟩
      intro j ne
      cases j <;> simp [value,z,u,v] <;> exact q _ (by simpa using ne)
    · refine ⟨.aux i,p,?_⟩
      intro j ne
      cases j <;> simp [value,z,u,v] <;> exact q _ (by simpa using ne)
    · refine ⟨.z,p,?_⟩
      intro j ne
      cases j <;> simp_all [value]
  · rintro ⟨i,p,q⟩
    cases i with
    | X j =>
      exact .inl ⟨q .z (by simp),funext fun k => q (.Y k) (by simp),
        funext fun k => q (.aux k) (by simp),j,p,fun r ne => q (.X r) (by simp [ne])⟩
    | Y j =>
      exact .inr (.inl ⟨q .z (by simp),funext fun k => q (.X k) (by simp),
        funext fun k => q (.aux k) (by simp),j,p,fun r ne => q (.Y r) (by simp [ne])⟩)
    | aux j =>
      exact .inr (.inr (.inl ⟨q .z (by simp),funext fun k => q (.X k) (by simp),
        funext fun k => q (.Y k) (by simp),j,p,fun r ne => q (.aux r) (by simp [ne])⟩))
    | z =>
      exact .inr (.inr (.inr ⟨p,funext fun k => q (.X k) (by simp),
        funext fun k => q (.Y k) (by simp),funext fun k => q (.aux k) (by simp)⟩))

variable [DecidableEq A] (t : Test m A)
variable {x y : Pose (N t+16)}

@[simp] theorem coord_eq (s r : Slot m A) : coord t s = coord t r ↔ s = r := by
  simp only [coord,idx_eq,Sum.inr.injEq]
  exact ⟨fun h => by simpa using congrArg (slotAt t) h,congrArg _⟩

omit [DecidableEq A] in
@[simp] theorem flag_eq (s r : Flag) : flag t s = flag t r ↔ s = r := by simp [flag]

@[simp] theorem flag_ne (h : Flag) (s : Slot m A) : flag t h ≠ coord t s := by
  simp [flag,coord]

@[simp] theorem coord_ne (s : Slot m A) (h : Flag) : coord t s ≠ flag t h :=
  Ne.symm (flag_ne t h s)

theorem step_flag (x : Pose (N t+16)) (h : Flag) :
    view t (toggle x (flag t h)) = ⟨Trace.toggle (view t x).flag h,(view t x).bits⟩ := by
  have u : (view t (toggle x (flag t h))).flag = Trace.toggle (view t x).flag h := by
    funext j; simp [Trace.toggle,toggle]
  have v : (view t (toggle x (flag t h))).bits = (view t x).bits := by
    apply value_ext; intro j; simp [toggle]
  rw [←u,←v]

theorem step_slot (x : Pose (N t+16)) (s : Slot m A) :
    (view t (toggle x (coord t s))).flag = (view t x).flag ∧
    Change (view t x).bits (view t (toggle x (coord t s))).bits := by
  refine ⟨funext fun h => by simp [toggle],(change_iff ..).mpr ⟨s,?_,?_⟩⟩
  · simp [toggle]
  · intro r h; simp [toggle,h]

theorem bits {legal : Pose (N t+16) → Fin (N t+16) → Prop}
    (p : Motion.Arc legal x y) :
    (view t x).bits = (view t y).bits ∨
    ((view t x).flag = (view t y).flag ∧ Change (view t x).bits (view t y).bits) := by
  obtain ⟨j,rfl,_⟩ := p
  rcases cover t j with ⟨h,rfl⟩ | ⟨s,rfl⟩
  · exact .inl (by rw [step_flag])
  · have u := step_slot t x s
    exact .inr ⟨u.1.symm,u.2⟩

theorem implement (f : Trace.Settings) {u v : State m A} (e : Change u v) :
    ∃ s, write t ⟨f,v⟩ = toggle (write t ⟨f,u⟩) (coord t s) ∧
      ∀ i, write t ⟨f,v⟩ = toggle (write t ⟨f,u⟩) i → i = coord t s := by
  obtain ⟨s,d,q⟩ := (change_iff _ _).mp e
  have eq : value v s = !value u s := by
    cases a : value u s <;> cases b : value v s <;> simp_all
  refine ⟨s,?_,?_⟩
  · funext i
    rcases cover t i with ⟨h,rfl⟩|⟨r,rfl⟩
    · simp [toggle]
    · by_cases m : r = s
      · subst r; simp [toggle,eq]
      · simp [toggle,m,q r m]
  · intro i h
    apply Classical.byContradiction
    intro ne
    have g := congrFun h (coord t s)
    simp [toggle,Ne.symm ne,eq] at g

theorem selector_fee (x y : Pose (N t+16)) :
    Trace.meter (view t) Logic.toll x y =
      if x (coord t .z) = y (coord t .z) then 0 else 1 := rfl

end Bloom.Pattern
