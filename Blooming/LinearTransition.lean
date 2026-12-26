import Blooming.LinearWitness

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

variable (G : Net m) (a b : Word m)
def loop (z : Bool) (x : Node m) := put z x x (canonical G a b x x)
def charge (x y : Node m) := 10+2*sideCost G a b x y
variable {x y : Node m}
theorem checked (bounds : Bounds (test G a b)) (e : adjacent G a b x y) (z : Bool) :
    Ordinary (test G a b) ⟨encode x,encode y,canonical G a b x y,z⟩ := by
  cases z
  · exact (valid_put bounds false x y _).mpr (Nat.le_of_eq (exact G a b x y e false))
  · exact (valid_put bounds true y x _).mpr (Nat.le_of_eq (exact G a b x y e true).symm)

theorem switch (bounds : Bounds (test G a b)) (e : adjacent G a b x y) :
    Steps (test G a b)
      (put false x y (canonical G a b x y))
      (put true y x (canonical G a b x y)) 1 1 := by
  have edge : Edit (test G a b)
      (put false x y (canonical G a b x y)) (put true y x (canonical G a b x y)) :=
    ⟨checked G a b bounds e false,checked G a b bounds e true,
      .inr (.inr (.inr ⟨Bool.false_ne_true,rfl,rfl,rfl⟩))⟩
  exact Trace.single (fee:=toll) edge

theorem open_step (bounds : Bounds (test G a b))
    (vx : Valid G a b x) (vy : Valid G a b y) (f : Flip x y) :
    Steps (test G a b) (loop G a b false x) (loop G a b true y) (charge G a b x y) 1 := by
  have e : adjacent G a b x y := ⟨vx,vy,.inr f⟩
  have lx : adjacent G a b x x := ⟨vx,vx,.inl rfl⟩
  have ly : adjacent G a b y y := ⟨vy,vy,.inl rfl⟩
  have u := local_step bounds (x:=x) (z:=false) (u:=canonical G a b x x)
    (v:=canonical G a b x y) (checked G a b bounds lx false) (checked G a b bounds e false) f
  have w := local_step bounds (x:=y) (z:=true) (u:=canonical G a b x y)
    (v:=canonical G a b y y) (checked G a b bounds e true) (checked G a b bounds ly true) f
  have delta := both G a b x y f
  rw [show charge G a b x y = auxCost G a b x x x y + 2 + 1 +
      (auxCost G a b x y y y + 2) by unfold charge; omega]
  exact (u.trans (switch G a b bounds e)).trans w

theorem transition (bounds : Bounds (test G a b))
    (vx : Valid G a b x) (vy : Valid G a b y) (f : Flip x y) (z : Bool) :
    Steps (test G a b) (loop G a b z x) (loop G a b (!z) y) (charge G a b x y) 1 := by
  cases z
  · exact open_step G a b bounds vx vy f
  · have eq : charge G a b x y = charge G a b y x := by
      unfold charge sideCost
      rw [symm]
    rw [eq]
    exact reverseRun (open_step G a b bounds vy vx f.symm)

end Bloom.Compact.Linear
