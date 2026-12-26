import Blooming.BitMachineMath

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

structure ReadReg (h : Word → Reg → Word) : Prop where
  boot : ∀ {i}, Num i → PolyTime (fun z => h z (.boot (i z)))
  scan : ∀ {i j k t}, Num i → Num j → Num k → Num t →
    PolyTime (fun z => h z (.scan (i z) (j z) (k z) (t z)))
  extra : ∀ {i j k t}, Num i → Num j → Num k → Num t →
    PolyTime (fun z => h z (.extra (i z) (j z) (k z) (t z)))
  cmp : ∀ {i j}, Num i → Num j → PolyTime (fun z => h z (.cmp (i z) (j z)))
  second : ∀ {i j}, Num i → Num j → ∀ b, PolyTime (fun z => h z (.second (i z) (j z) b))
  emit : ∀ {i}, Num i → ∀ b, PolyTime (fun z => h z (.emit (i z) b))
  answer : ∀ b, PolyTime (fun z => h z (.answer b))

def R (r : Word → Reg) := ∀ h, ReadReg h → PolyTime (fun z => h z (r z))

structure ReadAction (h : Word → Action → Word) : Prop where
  stop : ∀ b, PolyTime (fun z => h z (.stop b))
  go : ∀ {r}, R r → PolyTime (fun z => h z (.go (r z)))
  ask : ∀ p {i} {q : Word → Bool → Reg}, Num i → (∀ b, R (fun z => q z b)) →
    PolyTime (fun z => h z (.ask p (i z) (q z)))

def A (a : Word → Action) := ∀ h, ReadAction h → PolyTime (fun z => h z (a z))

variable {i j k t : Word → Nat}

theorem R.boot (p : Num i) : R (fun z => .boot (i z)) := fun _ h => h.boot p
theorem R.scan (p : Num i) (s : Num j) (r : Num k) (v : Num t) :
    R (fun z => .scan (i z) (j z) (k z) (t z)) := fun _ h => h.scan p s r v
theorem R.extra (p : Num i) (s : Num j) (r : Num k) (v : Num t) :
    R (fun z => .extra (i z) (j z) (k z) (t z)) := fun _ h => h.extra p s r v
theorem R.cmp (p : Num i) (s : Num j) :
    R (fun z => .cmp (i z) (j z)) := fun _ h => h.cmp p s
theorem R.second (p : Num i) (s : Num j) (b : Bool) :
    R (fun z => .second (i z) (j z) b) := fun _ h => h.second p s b
theorem R.emit (p : Num i) (b : Bool) :
    R (fun z => .emit (i z) b) := fun _ h => h.emit p b
theorem R.answer (b : Bool) : R (fun _ => .answer b) := fun _ h => h.answer b

theorem A.stop (b : Bool) : A (fun _ => .stop b) := fun _ h => h.stop b
theorem A.go {r : Word → Reg} (p : R r) : A (fun z => .go (r z)) := fun _ h => h.go p
theorem A.ask (p : Port) {q : Word → Bool → Reg} (s : Num i) (v : ∀ b, R (fun z => q z b)) :
    A (fun z => .ask p (i z) (q z)) := fun _ h => h.ask p s v

variable {x y : Word → Action}

theorem A.ifP {p : Word → Prop} [DecidablePred p] (f : Flag (fun z => decide (p z)))
    (a : A x) (b : A y) : A (fun z => if p z then x z else y z) :=
  fun h e => branchP (f:=h) f (a h e) (b h e)

theorem A.eq (a : A x) (e : ∀ z, x z = y z) : A y := (funext e) ▸ a

theorem A.stopFlag {p : Word → Bool} (f : Flag p) : A (fun z => .stop (p z)) := by
  intro h e
  refine polyTime_congr (fun z => ?_) (cond_poly f (e.stop true) (e.stop false))
  simp only [List.headD_cons]
  cases p z <;> rfl

end Bloom.Search.RealSpace.Radical.Bits.Machine
