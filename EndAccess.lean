import Blooming.UniformSignScalar
import Blooming.SweepRead
import Blooming.RealSpaceCoefficientCost
import Blooming.SearchSource
import Blooming.CompactPrint
import Blooming.BitMachineRows

namespace Bloom.Search.Binary.Turn

structure RawDrawing (n : Nat) where
  packet : Packet n
  vertices : List Target.PointQ

def RawDrawing.word {n : Nat} (d : RawDrawing n) := Target.code d.packet d.vertices

structure EndJob where
  n : Nat
  d : RawDrawing n
  s : Pose n
  i : Fin n

def EndJob.word (j : EndJob) := code j.d.word j.s (toggle j.s j.i)

end Bloom.Search.Binary.Turn

namespace Bloom.Search.Binary.Turn.EndJob
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → EndJob}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

theorem drawing (hj : Fast w (fun x => (j x).word)) :
    Fast w (fun x => (j x).d.word) := first (g:=fun x =>
      pairWords (Bridge.hinges (j x).s) (Bridge.hinges (toggle (j x).s (j x).i))) hj

theorem masks (hj : Fast w (fun x => (j x).word)) :
    Mask w (fun x => (j x).s) ∧ Mask w (fun x => toggle (j x).s (j x).i) := by
  unfold word code at hj
  exact ⟨first (second hj),second (second hj)⟩

theorem size (hj : Fast w (fun x => (j x).word)) :
    Len w (fun x => (j x).n) :=
  (masks hj).1.len.change fun _ => by simp [Bridge.hinges]

theorem bit (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    Bit w (fun x => (j x).s (f x)) := (masks hj).1.test hf

private theorem unique {n : Nat} (i : Fin n) (l : List (Fin n)) (d : l.Nodup) :
    (l.flatMap fun k => if k = i then rep k.val else []) =
      if i ∈ l then rep i.val else [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,h⟩ := List.nodup_cons.mp d
    by_cases e : a = i
    · subst a; simp [ih h,na]
    · simp [e,Ne.symm e,ih h]

theorem index (hj : Fast w (fun x => (j x).word)) :
    Len w (fun x => (j x).i.val) := by
  let n x := (j x).n
  let t (p : Mark n) : Fin (j p.1).n := p.2
  have h : Idx (more w n) t := idx w n
  have hm := masks (j:=fun p : Mark n => j p.1) (hj.lift n)
  have same := (hm.1.test h).eq (hm.2.test h)
  apply Fast.change (loop (size hj) (same.branch (Fast.const []) h))
  intro x
  have eq (u : EndJob) (k : Fin u.n) :
      (if decide ([u.s k] = [toggle u.s u.i k]) then [] else rep k.val) =
      if k = u.i then rep k.val else [] := by
    by_cases e : k = u.i <;> simp [toggle,e]
  simp only [t,eq]
  rw [unique _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

theorem raw (hj : Fast w (fun x => (j x).word)) :
    Fast w (fun x => Binary.tail (j x).d.packet) := by
  apply Fast.change (parse_start.via (fun x => (j x).d.word) (drawing hj))
  intro x
  let d := (j x).d
  have e : d.word = Target.natural (j x).n ++ (Target.natural d.vertices.length ++
      (d.vertices.flatMap Target.point ++ Binary.tail d.packet)) := by
    simp only [RawDrawing.word,Target.code,List.append_assoc]
    rfl
  have b : d.vertices.length ≤ d.word.length := by
    have v := point_size d.vertices
    rw [e]
    simp only [List.length_append]
    omega
  have h := congrArg number e
  rw [number_read] at h
  change skip (min (number (number d.word).2).1 d.word.length) (number (number d.word).2).2 = _
  rw [h]
  simp only [number_read,min_eq_left b,skip_read]
  rfl

theorem parent (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    Len w (fun x => ((j x).d.packet.tree.parent (f x)).val) := by
  have p := (source (raw hj) (size hj)).parent id (Fast.self w) f hf
  simp only [id_eq,parseTail_ok] at p
  exact p

end Bloom.Search.Binary.Turn.EndJob

namespace Bloom.Search.Binary.Turn.EndJob
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → EndJob}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

open SectionI.Reg (ratWord_represents)
open SectionI.Reg4 (normW_polyTime normW_ratWord)
open SectionF.SignedRationalField (ratAdd_polyTime ratMul_polyTime)
open SectionF.SupportingPlaneProgram (Represents)

private theorem scalarWord {v : X → Word} (h : Fast w v) :
    Fast w (fun x => ratWord (Binary.scalar (v x)).1) := by
  have d := h.tail.numTail.numBits
  have r := h.sign.pair (h.tail.numBits.pair d)
  apply Fast.change (d.emptyValue.branch (Fast.const (ratWord 0)) (r.call normW_polyTime))
  intro x
  simp only [decide_eq_true_eq]
  exact norm_ok _

private theorem tripleWord {v : X → Word} (h : Fast w v) (k : Fin 3) :
    Fast w (fun x => ratWord ((readMany scalar 3 (v x)).1 k)) := by
  have a : Shrink (fun v => (scalar v).2) := ⟨(Fast.self id).after.done,after_small⟩
  apply Fast.change (scalarWord (h.iter a (Len.const k.val)))
  intro x
  simp only [fetch]

private theorem normalWord (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) (k : Fin 3) :
    Fast w (fun x => ratWord ((j x).d.packet.data (.inl (g x,k)))) := by
  apply Fast.change (tripleWord ((raw hj).iter face_shrink hg) k)
  intro x
  change _ = ratWord (((extract (j x).d.packet).planes (g x)).1 k)
  rw [← parseTail_ok,plane]
  rfl

theorem normal (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) (k : Fin 3) :
    Fast w (fun x => Binary.rational ((j x).d.packet.data (.inl (g x,k)))) :=
  (normalWord hj hg k).rational

theorem offset (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Fast w (fun x => Binary.rational ((j x).d.packet.data (.inr (.inl (g x))))) := by
  apply Fast.change ((raw hj).iter face_shrink hg).after.after.after.scalar
  intro x
  change _ = Binary.rational (((extract (j x).d.packet).planes (g x)).2)
  rw [← parseTail_ok,plane]
  simp only [readFace,remaining]
  rfl

theorem pin (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) (k : Fin 3) :
    Fast w (fun x => Binary.rational ((j x).d.packet.data (.inr (.inr (f x,k))))) := by
  have start := (raw hj).iter face_shrink ((size hj).add (Len.const 1))
  apply Fast.change (tripleWord (start.iter hinge_shrink hf).numTail k).rational
  intro x
  change _ = Binary.rational (((extract (j x).d.packet).joints (f x)).2 k)
  rw [← parseTail_ok,hinge]
  rfl

private theorem square {a : X → ℚ} (h : Fast w (fun x => ratWord (a x))) :
    Fast w (fun x => ratWord (a x * a x)) :=
  (((h.pair h).call ratMul_polyTime).call normW_polyTime).change fun x =>
    normW_ratWord (Represents.mul (ratWord_represents (a x)) (ratWord_represents (a x)))

private theorem plus {a b : X → ℚ} (h : Fast w (fun x => ratWord (a x)))
    (k : Fast w (fun x => ratWord (b x))) : Fast w (fun x => ratWord (a x + b x)) :=
  (((h.pair k).call ratAdd_polyTime).call normW_polyTime).change fun x =>
    normW_ratWord (Represents.add (ratWord_represents (a x)) (ratWord_represents (b x)))

theorem normSq (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Fast w (fun x => Binary.rational (RealSpace.Budget.normSq (j x).d.packet.data (g x))) :=
  (plus (plus (square (normalWord hj hg 0)) (square (normalWord hj hg 1)))
    (square (normalWord hj hg 2))).rational

theorem dictionary (hj : Fast w (fun x => (j x).word)) :
    Dictionary w (fun x => RealSpace.Budget.roots (j x).d.packet) := by
  let n x := (j x).n+1
  have h := normSq (j:=fun p : Mark n => j p.1) (g:=fun p => p.2) (hj.lift n) (idx w n)
  apply Fast.change (Compact.Emit.run ((size hj).add (Len.const 1)) h)
  intro x
  simp only [RealSpace.Budget.roots,List.map_map]
  rfl

end Bloom.Search.Binary.Turn.EndJob

namespace Bloom.Search.Binary.Turn.EndJob
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → EndJob}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

variable {a b k : X → Nat}

theorem minus (u : Len w a) (v : Len w b) : Len w (fun x => a x - b x) :=
  (u.drop v).len.change fun _ => by simp [rep]

def up (u : EndJob) : Face u.n → Face u.n :=
  Fin.cases 0 u.d.packet.tree.parent

theorem upFast (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Idx w (fun x => up (j x) (g x)) := by
  let i (x : X) : Fin (j x).n := ⟨(g x).val-1,by
    have := (g x).isLt
    have := (j x).i.isLt
    omega⟩
  have h : Idx w i := minus hg (Len.const 1)
  have p := parent (f:=i) hj h
  apply Fast.change ((Fast.eq hg (Len.const 0)).branch (Len.const 0) p)
  intro x
  have e (u : EndJob) (z : Face u.n) (y : Fin u.n) (hy : y.val = z.val - 1) :
      (if decide (rep z.val = rep 0) then rep 0 else rep (u.d.packet.tree.parent y).val) =
      rep (up u z).val := by
    cases z using Fin.cases with
    | zero => rfl
    | succ z =>
      have yz : y = z := Fin.ext (by simpa using hy)
      simp [up,yz,rep,List.replicate_succ]
  exact e _ _ _ rfl

private abbrev Runner := (u : EndJob) × Face u.n

private def reg (u : EndJob) (i : Face u.n) :=
  pairWords u.word (unary i.val ++ rep (u.n - i.val))

private def output (p : Runner) := reg p.1 p.2
private def tick (p : Runner) : Runner := ⟨p.1,up p.1 p.2⟩

private theorem width (u : EndJob) (i : Face u.n) :
    (reg u i).length = 2*u.word.length + u.n + 2 := by
  simp only [reg,pairWords_length,List.length_append,unary_length,rep,List.length_replicate]
  have := i.isLt
  omega

private theorem write (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Fast w (fun x => reg (j x) (g x)) :=
  hj.pair (hg.code.cat (minus (size hj) hg))

private theorem read (h : Fast w (fun x => reg (j x) (g x))) :
    Fast w (fun x => (j x).word) ∧ Idx w g := by
  unfold reg at h
  exact ⟨first h,(second h).tally.change fun _ => by simp only [count_unary]⟩

private theorem run : Fast output (fun p => output (tick p)) := by
  obtain ⟨h,k⟩ := read (w:=output) (j:=Sigma.fst) (g:=Sigma.snd) (Fast.self output)
  exact write h (upFast h k)

private theorem tick_eq (u : EndJob) (m : Nat) (i : Face u.n) :
    tick^[m] (⟨u,i⟩ : Runner) = ⟨u,(up u)^[m] i⟩ := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply]; exact ih _

private theorem run_eq (u : EndJob) (m : Nat) (i : Face u.n) :
    output (tick^[m] (⟨u,i⟩ : Runner)) = reg u ((up u)^[m] i) := by
  rw [tick_eq]
  rfl

theorem ancestor (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) (hk : Len w k) :
    Idx w (fun x => (up (j x))^[k x] (g x)) := by
  have init : Fast w (fun x => output ⟨j x,g x⟩) := write hj hg
  have q := iterateFast (e:=output) (step:=tick) (start:=fun x : X => ⟨j x,g x⟩) run 0
    (fun p => by simp only [output,tick,width,Nat.add_zero,le_refl]) init hk
  have h : Fast w (fun x => reg (j x) ((up (j x))^[k x] (g x))) := by
    exact q.change (fun x => run_eq (j x) (k x) (g x))
  exact (read (j:=j) (g:=fun x => (up (j x))^[k x] (g x)) h).2

end Bloom.Search.Binary.Turn.EndJob

namespace Bloom.Search.Binary.Turn.EndJob
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → EndJob}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

open RealSpace

variable {m : Mode} {t : X → Test}

def Member (j : X → EndJob) (m : Mode) (t : X → Test) :=
  ∀ x, ∃ q ∈ systems (j x).d.packet m (j x).s (j x).i, t x ∈ q

theorem gates (ht : Member j m t) (x : X) : (t x).gate.length ≤ 14 := by
  obtain ⟨_,hq,e⟩ := ht x
  exact (Budget.input _ _ _ hq _ e).1

theorem small (ht : Member j m t) (x : X) : (t x).small := by
  obtain ⟨q,hq,e⟩ := ht x
  exact ((bounds _ _ _ _).2 q hq).2 _ e

theorem fromHeight {a : X → K} (hj : Fast w (fun x => (j x).word))
    (h : ∀ x, Budget.Scalar (j x).d.packet (a x) (Budget.inputHeight (j x).n))
    (r : Local w a) : Scalar w a (fun x => Budget.roots (j x).d.packet) := by
  refine Scalar.of_short r (dictionary hj) (fun x => (h x).2.1) ?_
  obtain ⟨f,hf,e⟩ := size hj
  obtain ⟨c,k,u⟩ := polyTime_output_length hf
  have p := PolynomialBound.constant
  refine ⟨_,(p 514).mul ((p 24).add ((p 16).mul (.power c k))),fun x => (h x).1.trans ?_⟩
  have v := u (w x)
  rw [e] at v
  simp only [rep,List.length_replicate] at v
  exact Nat.mul_le_mul_left 514 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 v) 24)

theorem value (hj : Fast w (fun x => (j x).word)) (ht : Member j m t)
    (i : Nat) (hi : i ≤ 16) (r : Local w (fun x => (t x).value.code.get i)) :
    Scalar w (fun x => (t x).value.code.get i) (fun x => Budget.roots (j x).d.packet) := by
  refine fromHeight hj (fun x => ?_) r
  obtain ⟨_,hq,e⟩ := ht x
  exact (Budget.input _ _ _ hq _ e).2.1.2 i (by omega)

theorem gate (hj : Fast w (fun x => (j x).word)) (ht : Member j m t)
    (k i : Nat) (hi : i ≤ 16) (r : Local w (fun x => (condAt (t x) k).2.code.get i)) :
    Scalar w (fun x => (condAt (t x) k).2.code.get i) (fun x => Budget.roots (j x).d.packet) := by
  refine fromHeight hj (fun x => ?_) r
  obtain ⟨_,hq,e⟩ := ht x
  by_cases good : k < (t x).gate.length
  · have mem : condAt (t x) k ∈ (t x).gate := by
      simp only [condAt,List.getElem?_eq_getElem good,Option.getD_some]
      exact List.getElem_mem _
    exact ((Budget.input _ _ _ hq _ e).2.2 _ mem).2 i (by omega)
  · simp only [condAt,List.getElem?_eq_none (Nat.le_of_not_lt good),Option.getD_none]
    exact Budget.expr_cost (k:=24+16*(j x).n) Budget.Expr.z i (by omega)

end Bloom.Search.Binary.Turn.EndJob

namespace Bloom.Search.Binary.Turn.EndJob
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → EndJob}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

private def atDepth (u : EndJob) (z : Face u.n) (m : Nat) :=
  if (up u)^[m] z = 0 then ([] : Word) else [true]

private theorem depth_ok (u : EndJob) (k : Nat) (z : Face u.n)
    (e : (u.d.packet.tree.path z).length ≤ k) :
    ((List.finRange k).flatMap fun i => atDepth u z i.val) =
      rep (u.d.packet.tree.path z).length := by
  induction k generalizing z with
  | zero =>
    rw [Nat.eq_zero_of_le_zero e]
    rfl
  | succ k ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    have step (i : Fin k) : atDepth u z i.succ.val = atDepth u (up u z) i.val := by
      rw [atDepth,atDepth,Fin.val_succ,Function.iterate_succ_apply]
    simp only [step]
    cases z using Fin.cases with
    | zero =>
      rw [show up u 0 = 0 from rfl,ih 0 (by simp [u.d.packet.tree.root])]
      rfl
    | succ i =>
      rw [u.d.packet.tree.step,List.length_append,List.length_singleton] at e ⊢
      rw [show up u i.succ = u.d.packet.tree.parent i from rfl,ih _ (by omega)]
      simp [atDepth,rep,List.replicate_succ]

private theorem at_ok (u : EndJob) (z : Face u.n) (i k : Nat)
    (e : i+k+1 = (u.d.packet.tree.path z).length) :
    ((up u)^[k] z).val-1 = ((u.d.packet.tree.path z)[i]'(by omega)).val := by
  induction k generalizing z with
  | zero =>
    cases z using Fin.cases with
    | zero => simp [u.d.packet.tree.root] at e
    | succ j =>
      rw [u.d.packet.tree.step,List.length_append,List.length_singleton] at e
      have h : i = (u.d.packet.tree.path (u.d.packet.tree.parent j)).length := by omega
      simp [u.d.packet.tree.step,h]
  | succ k ih =>
    cases z using Fin.cases with
    | zero => simp [u.d.packet.tree.root] at e
    | succ j =>
      rw [u.d.packet.tree.step,List.length_append,List.length_singleton] at e
      rw [Function.iterate_succ_apply,show up u j.succ = u.d.packet.tree.parent j from rfl]
      have a := ih (u.d.packet.tree.parent j) (by omega)
      simpa only [u.d.packet.tree.step,List.getElem_append_left (show
        i < (u.d.packet.tree.path (u.d.packet.tree.parent j)).length by omega)] using a

theorem pathSize (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Len w (fun x => ((j x).d.packet.tree.path (g x)).length) := by
  let n x := (j x).n
  have h := ancestor (j:=fun p : Mark n => j p.1) (g:=fun p => g p.1)
    (hj.lift n) (hg.lift n) (idx w n)
  apply Fast.change (loop (size hj) ((Fast.eq h (Len.const 0)).branch
    (Fast.const []) (Fast.const [true])))
  intro x
  have eq (u : EndJob) (z : Face u.n) (m : Nat) :
      (if decide (rep ((up u)^[m] z).val = rep 0) then [] else [true]) = atDepth u z m := by
    have e (a : Face u.n) : rep a.val = rep 0 ↔ a = 0 := by
      constructor
      · intro he
        exact Fin.ext (by simpa [rep] using congrArg List.length he)
      · rintro rfl; rfl
    simp only [atDepth,decide_eq_true_eq,e]
  simp only [eq]
  exact depth_ok (j x) (j x).n (g x) (by
    simpa using ((j x).d.packet.tree.once (g x)).length_le_card)

theorem pathAt {i : ∀ x, Fin (((j x).d.packet.tree.path (g x)).length)}
    (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) (hi : Idx w i) :
    Idx w (fun x => ((j x).d.packet.tree.path (g x)).get (i x)) := by
  have h := ancestor hj hg (minus (pathSize hj hg) (hi.add (Len.const 1)))
  apply Fast.change (minus h (Len.const 1))
  intro x
  exact congrArg rep (at_ok (j x) (g x) (i x).val
    (((j x).d.packet.tree.path (g x)).length - ((i x).val+1)) (by have := (i x).isLt; omega))

theorem path (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Fast w (fun x => SectionF.RegisteredListFold.encodeList
      (((j x).d.packet.tree.path (g x)).map fun i => rep i.val)) := by
  let n x := ((j x).d.packet.tree.path (g x)).length
  have h := pathAt (j:=fun p : Mark n => j p.1) (g:=fun p => g p.1) (i:=fun p => p.2)
    (hj.lift n) (hg.lift n) (idx w n)
  apply Fast.change (Compact.Emit.run (pathSize hj hg) h)
  intro x
  have e (u : EndJob) (z : Face u.n) : (List.finRange (u.d.packet.tree.path z).length).map
      (fun i => rep ((u.d.packet.tree.path z).get i).val) =
      (u.d.packet.tree.path z).map fun i => rep i.val := by
    apply List.ext_getElem <;> simp
  exact congrArg SectionF.RegisteredListFold.encodeList (e (j x) (g x))

end Bloom.Search.Binary.Turn.EndJob
