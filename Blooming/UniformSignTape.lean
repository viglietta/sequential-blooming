import Blooming.UniformSignScan

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

open scoped Classical
noncomputable section

def taps (i : Nat) (k : Kind ℚ) (l : Stages) := (l.map Prod.fst).map (bitEnv i k)
def keys (i : Nat) (l : Stages) := l.map fun t => slotDigit i t.2

def ascend (k : Chip) (a : Env Stamp × Digit) := inspect a.1 k a.2
def descend (p : Option Port) (r : Reply) := r p

def sweep (k : Kind ℚ) (i : Nat) (x : Term) (l : Stages) (u : List Reply) :=
  ((taps i k l).zip (keys i l)).foldl (scanStep ascend) (chip i x,u)

theorem sweep_run (i : Nat) (l : Stages) {k : Kind ℚ} {x : Term} (h : Inherits x k)
    (u : List Reply) :
    (sweep k i x l u).1 = chip i (stack l x) ∧
    ∀ p out, (sweep k i x l u).2.foldl (scanStep descend) (p,out) =
      u.foldl (scanStep descend) ((wind l x p).1,keys i (wind l x p).2 ++ out) := by
  induction l generalizing x u with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons z l ih =>
    rcases z with ⟨q,s⟩
    have a : sweep k i x ((q,s)::l) u = sweep k i (draw q x s) l (answer i x q s :: u) := by
      simp only [sweep,taps,keys,List.map_cons,List.zip_cons_cons,List.foldl_cons,scanStep,
        ascend,inspect_eq h]
    rw [a]
    have b := ih (upstream h q s) (answer i x q s :: u)
    refine ⟨b.1,fun p out => ?_⟩
    rw [b.2]
    rfl

variable {X : Type} {w : X → Word} {x : X → Term} {i : X → Nat} {l : X → Stages}

set_option maxHeartbeats 150000 in
theorem scan_stages (a : Knows w (fun u => chip (i u) (x u)))
    (b : Stream w (fun u => taps (i u) (x u).head (l u)))
    (c : Stream w (fun u => keys (i u) (l u))) :
    Knows w (fun u => chip (i u) (stack (l u) (x u))) ∧
    ∀ {p : X → Option Port}, Knows w p →
    Knows w (fun u => (wind (l u) (x u) (p u)).1) ∧
    Stream w (fun u => keys (i u) (wind (l u) (x u) (p u)).2) := by
  have z := b.zip c (by intro u;simp [taps,keys])
  have up := scan_time ascend a z
  have fst (u : X) := sweep_run (i u) (l u) (x:=x u) (k:=(x u).head) (fun _ h => h) []
  constructor
  · have e : (fun u => (scan ascend (chip (i u) (x u))
        ((taps (i u) (x u).head (l u)).zip (keys (i u) (l u)))).1) =
        fun u => chip (i u) (stack (l u) (x u)) := by
      funext u
      simpa only [scan,sweep] using (fst u).1
    exact e ▸ up.1
  intro p h
  have dn := scan_time descend h up.2
  have endAt (u : X) : scan descend (p u)
      (scan ascend (chip (i u) (x u)) ((taps (i u) (x u).head (l u)).zip (keys (i u) (l u)))).2 =
      ((wind (l u) (x u) (p u)).1,keys (i u) (wind (l u) (x u) (p u)).2) := by
    simpa only [scan,sweep,List.append_nil,List.foldl_nil] using (fst u).2 (p u) []
  have h1 := dn.1
  have h2 := dn.2
  simp only [endAt] at h1 h2
  exact ⟨h1,h2⟩

end
end Bloom.Search.RealSpace.Radical.Uniform
