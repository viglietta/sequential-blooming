import Blooming.CompactWeights

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Bridge Complexity ConvexUnfolding
open SectionE.RegisteredPairMaps SectionF.RegisteredListFold TargetRuntime.BinaryArithmetic
open SectionI.Reg (rep)

def packet (m n : Nat) (t : Word) (ws : List Word) : Word :=
  pairWords (rep m) (pairWords (rep n) (pairWords t (encodeList ws)))

def make (m n : Nat) (w : Site m n → Nat) (t : Nat) : Logic.Test (m+2) (Aux m n) :=
  ⟨w,Compact.more m n,more_mem,more_nd _ _,t,Compact.first m,second m⟩

def Problem (v : Word) :=
  ∃ m n t ws, packet m n t ws = v ∧
    ∃ w : Site m n → Nat, ws.map value = (all m n).map w ∧ Puzzle (make m n w (value t))

theorem unique_list : Function.Injective encodeList := by
  intro l k h
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons x xs => exact (pairWords_ne_nil _ _ h.symm).elim
  | cons x xs ih =>
    cases k with
    | nil => exact (pairWords_ne_nil _ _ h).elim
    | cons y ys =>
      have p := congrArg firstWord h
      have q := congrArg secondWord h
      simp only [encodeList,firstWord_pair,secondWord_pair] at p q
      rw [p,ih q]

theorem packet_inj {m n k l : Nat} {t s : Word} {a b : List Word}
    (h : packet m n t a = packet k l s b) : m=k ∧ n=l ∧ t=s ∧ a=b := by
  have p := congrArg (fun x => (firstWord x).length) h
  have q := congrArg (fun x => (firstWord (secondWord x)).length) h
  have r := congrArg (fun x => firstWord (secondWord (secondWord x))) h
  have z := congrArg (fun x => secondWord (secondWord (secondWord x))) h
  simp only [packet,firstWord_pair,secondWord_pair,rep,List.length_replicate] at p q r z
  exact ⟨p,q,r,unique_list z⟩

theorem problem_iff {m n : Nat} {t : Word} {ws : List Word} {w : Site m n → Nat}
    (good : ws.map value = (all m n).map w) :
    Problem (packet m n t ws) ↔ Puzzle (make m n w (value t)) := by
  constructor
  · rintro ⟨k,l,s,ys,h,g,e,p⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := packet_inj h
    have same : w = g := funext fun i => List.map_inj_left.mp (good.symm.trans e) i (all_mem i)
    rw [same]
    exact p
  exact fun p => ⟨_,_,_,_,rfl,w,good,p⟩

def threshold (d : Fixed) := targetOut (rows (table d.G d.a d.b))
def output (d : Fixed) := packet d.m d.G.length (threshold d) (weights d)

theorem threshold_spec (d : Fixed) : value (threshold d) = (register d).T :=
  target_correct _

theorem list_spec (d : Fixed) :
    (weights d).map value = (all d.m d.G.length).map (register d).weight := by
  rw [weights,List.map_map]
  simp only [Function.comp_def,weight_spec]

theorem output_spec (d : Fixed) : Problem (output d) ↔ Puzzle (register d) := by
  rw [output,problem_iff (list_spec d),threshold_spec]
  rfl

theorem print : Fast encode output :=
  width.pair (raw_graph.number.pair ((print_time.call target_time).pair all_weights))

theorem source (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → Fixed, PolyTime (fun w => output (i w)) ∧
      ∀ w, A w ↔ Puzzle (register (i w)) := by
  obtain ⟨i,time,e⟩ := signed_source A h
  obtain ⟨g,t,ok⟩ := print
  exact ⟨i,polyTime_congr (fun w => ok (i w)) (t.comp time),e⟩

theorem hard_numeric (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ g : Word → Word, PolyTime g ∧ ∀ w, A w ↔ Problem (g w) := by
  obtain ⟨i,time,e⟩ := source A h
  exact ⟨_,time,fun w => (e w).trans (output_spec _).symm⟩

end Bloom.Compact.Emit
