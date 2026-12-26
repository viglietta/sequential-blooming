import Blooming.BitMachineRadicals
import Blooming.UniformSignAccess

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

variable {X : Type} {input : X → Word} {q : X → Code} {x : X → K} {l : X → List ℚ}

theorem rational_service (t : Ordering) (h : Uniform.Readable input q) (s : Sized input q) :
    Nonempty (Service input (fun a => decide (order (q a).run = t))) := by
  obtain ⟨look,time,ok⟩ := Uniform.label_time t h
  exact serve t time (fun a path bits => ok ⟨a,path,bits⟩) s

theorem rational_space {c : Word → Code} (t : Ordering)
    (h : Uniform.Readable id c) (s : Sized id c) :
    TapeSpace.InPSPACE (fun w => order (c w).run = t) :=
  uniform t (Uniform.natural t h) s

theorem radical_service (t : Ordering)
    (h : Uniform.Readable input (fun a => program (x a) (l a)))
    (cover : ∀ a, (x a).roots ⊆ l a) (s : Compact input x l) :
    Nonempty (Service input (fun a => decide ((x a).sign = t))) := by
  have e : (fun a => decide (order (program (x a) (l a)).run = t)) =
      (fun a => decide ((x a).sign = t)) := by
    funext a
    rw [program_order (cover a)]
  rw [← e]
  exact rational_service t h s.sized

def Holds (t : Ordering) (x : K) : Prop :=
  match t with
  | .lt => x.val < 0
  | .eq => x.val = 0
  | .gt => 0 < x.val

theorem holds (t : Ordering) (x : K) : x.sign = t ↔ Holds t x := by
  cases t
  · exact x.sign_spec.1
  · exact x.sign_spec.2.1
  · exact x.sign_spec.2.2

theorem radical_space {x : Word → K} {l : Word → List ℚ} (t : Ordering)
    (h : Uniform.Readable id (fun a => program (x a) (l a)))
    (cover : ∀ a, (x a).roots ⊆ l a) (s : Compact id x l) :
    TapeSpace.InPSPACE (fun w => Holds t (x w)) := by
  obtain ⟨a⟩ := radical_service t h cover s
  simpa only [decide_eq_true_eq,holds] using a.space

theorem gate_space {x : Word → K} {p : Nat → Nat} (t : Ordering)
    (h : Uniform.Readable id (fun w => (x w).gate.code))
    (hp : PolynomialBound p)
    (f : ∀ w, let n := p w.length
              0 < n ∧ (x w).height ≤ n ∧ (x w).basis.length ≤ n ∧ FitsList n (x w).inputs) :
    TapeSpace.InPSPACE (fun w => Holds t (x w)) :=
  radical_space (x:=x) (l:=fun w => (x w).basis) t h
    (fun _ _ m => List.mem_dedup.mpr m) (Compact.canonical hp f)

end Bloom.Search.RealSpace.Radical.Bits.Machine
