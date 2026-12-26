import Blooming.SignedDistance

namespace Bloom.Signed.Detour
open MachineGraph
open SingleCut (Instance)
open Logic (Word)
variable {n k : Nat}

abbrev width (n k : Nat) := (n+2)+(k+2)
abbrev W (n k : Nat) := Word (width n k)

def L (x : W n k) : Node n := fun i => x (i.castAdd (k+2))
def R (x : W n k) : Long.V k := fun i => x (i.natAdd (n+2))
def junk (k : Nat) : Long.V k := fun _ => true
def blank (n : Nat) : Node n := fun _ => false
def fast (k : Nat) (a : Node n) : W n k := Fin.append a (junk k)
def slow (n : Nat) (b : Word k) : W n k := Fin.append (blank n) (Long.holder b)

@[simp] theorem fastL (a : Node n) : L (fast k a) = a := by funext i; simp [L,fast]
@[simp] theorem fastR (a : Node n) : R (fast k a) = junk k := by funext i; simp [R,fast]
@[simp] theorem slowL (b : Word k) : L (slow n b) = blank n := by funext i; simp [L,slow]
@[simp] theorem slowR (b : Word k) : R (slow n b) = Long.holder b := by funext i; simp [R,slow]

theorem ext {x y : W n k} (h : L x = L y) (g : R x = R y) : x = y := by
  funext i
  exact Fin.addCases (fun j => congrFun h j) (fun j => congrFun g j) i

abbrev source (n k : Nat) := fast k (start n)
abbrev target (n k : Nat) := fast k (stop n)
abbrev low (n k : Nat) := slow n (k:=k) (fun _ => false)
abbrev high (n k : Nat) := slow n (k:=k) (fun _ => true)

def Main (x : W n k) := R x = junk k
def Counter (x : W n k) := L x = blank n ∧ Long.normal (R x)

theorem exclusive {x : W n k} (h : Main x) (g : Counter x) : False := by
  have e := g.2.1
  rw [show R x = _ from h] at e
  contradiction

theorem main_fast (a : Node n) : Main (fast k a) := fastR _
theorem count_slow (b : Word k) : Counter (slow n b) := ⟨slowL _,by rw [slowR]; exact ⟨rfl,rfl⟩⟩

def bridge (x y : W n k) :=
  (x = source n k ∧ y = low n k) ∨ (x = target n k ∧ y = high n k)

def Edge (I : Instance n) (x y : W n k) :=
  (Main x ∧ Main y ∧ adjacent I (L x) (L y)) ∨
  (Counter x ∧ Counter y ∧ Long.Adj (R x) (R y)) ∨ bridge x y ∨ bridge y x

variable {I : Instance n} {x y : W n k}

theorem symm (h : Edge I x y) : Edge I y x := by
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|c|c
  · exact .inl ⟨b,a,symmetry c⟩
  · exact .inr (.inl ⟨b,a,Long.symm c⟩)
  · exact .inr (.inr (.inr c))
  · exact .inr (.inr (.inl c))

theorem lift_edge {a b : Node n} (h : adjacent I a b) :
    Edge I (fast k a) (fast k b) :=
  .inl ⟨main_fast _,main_fast _,by rwa [fastL,fastL]⟩

theorem loopS : Edge I (source n k) (source n k) := lift_edge (graph I).source
theorem loopT : Edge I (target n k) (target n k) := lift_edge (graph I).finish

theorem tags (h : Edge I x y) : (Main x ∧ Valid (L x)) ∨ Counter x := by
  rcases h with ⟨a,_,c⟩|⟨a,_⟩|(⟨rfl,_⟩|⟨rfl,_⟩)|(⟨_,rfl⟩|⟨_,rfl⟩)
  · exact .inl ⟨a,allowed c⟩
  · exact .inr a
  · exact .inl ⟨main_fast _,.inl (fastL _)⟩
  · exact .inl ⟨main_fast _,.inr (.inl (fastL _))⟩
  · exact .inr (count_slow _)
  · exact .inr (count_slow _)

theorem first (h : Edge I x y) (a : L x (tagS n) = true) : x = source n k := by
  rcases tags h with ⟨m,v⟩|c
  · apply ext _ (m.trans (fastR _).symm)
    rw [fastL]
    rcases v with v|v|v
    · exact v
    · simp [v,stop,tagS,tagT] at a
    · rw [v.1] at a; contradiction
  · rw [c.1] at a; contradiction

theorem last (h : Edge I x y) (a : L y (tagT n) = true) : y = target n k := by
  rcases tags (symm h) with ⟨m,v⟩|c
  · apply ext _ (m.trans (fastR _).symm)
    rw [fastL]
    rcases v with v|v|v
    · simp [v,start,tagS,tagT] at a
    · exact v
    · rw [v.2] at a; contradiction
  · rw [c.1] at a; contradiction

end Bloom.Signed.Detour
