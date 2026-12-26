import Blooming.Route

namespace Bloom.Once

open Logic Pattern Route
variable {m : Nat} {A : Type}

def retarget (t : Test m A) (i j : Fin m) : Test m A := { t with first := i, second := j }

theorem bounds {t : Test m A} (h : Bounds t) (i j : Fin m) : Bounds (retarget t i j) :=
  ⟨h.pos, h.limit⟩

variable {n : Nat}

def only (L : Pose n → Fin n → Prop) (s : Pose n) (i : Fin n) := s i = false ∧ L s i

end Bloom.Once
