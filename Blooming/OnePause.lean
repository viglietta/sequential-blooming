import Blooming.SignedOpening
import Pause

namespace Bloom.Spare
open Logic
variable {m : Nat} {A : Type} [DecidableEq A]

def Works (t : Test m A) (i : A) :=
  let m : ℝ := M t
  let k : ℝ := K t
  let v : ℝ := t.T
  let d : ℝ := weight t i
  let z := Pause.stop m k d
  0 < z ∧ z < 1 ∧
  1/8 ≤ Pause.L m k v z d - Pause.Le v ∧
  1/8 ≤ Pause.Um v - Pause.U m k v z d ∧
  1/8 ≤ Pause.L m k v 1 0 - Pause.Lm m k v ∧
  1/8 ≤ Pause.Ue m k v - Pause.U m k v 1 0 ∧
  (∀ x e, Pause.OnRoute m k d x e → Pause.Ordinary m k v x e) ∧
  (∀ W, |W| ≤ m/20000 → 49*m/1000 < Pause.J m W)

def Shortcut (t : Test m A) (f : Word m) :=
  ∃ i a, Prepared t f i a ∧ Works t i

theorem Ready.shortcut {t : Test m A} {f : Word m} (r : Ready t f) : Shortcut t f := by
  obtain ⟨i,_,⟨p,q,r,s⟩,a,b⟩ := r
  exact ⟨i,a,b,Pause.one_pause p q r s⟩

theorem signed {n : Nat} (I : SingleCut.Instance n) :
    Shortcut (Signed.register I) (MachineGraph.stop n) :=
  (Signed.spare I).shortcut

theorem original (M : Complexity.Machine) (c k : Nat) (w : Complexity.Word) :
    Shortcut (MachineGraph.tests M c k w)
      (MachineGraph.stop (Bridge.Sim.size M (Bridge.Sim.width c k w))) :=
  (machine M c k w).shortcut

end Bloom.Spare
