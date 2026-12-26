import Blooming.EmitPlaneAngle

namespace Bloom.Plan.EmitPlane
open Compact Compact.Emit Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
noncomputable section

variable {D : Type} {w : D → Word} {m : D → Nat}

private theorem bool_eval {b : D → Bool} (h : Bit w b) (F : Bool → D → Bool)
    (k : ∀ t, Bit w (F t)) :
    Bit w (fun x => F (b x) x) :=
  (h.branch (k true) (k false)).change (fun x => by cases e : b x <;> simp [e])

private theorem equal_bits {a b : D → Bool} (x : Bit w a) (y : Bit w b) :
    Bit w (fun i => a i == b i) :=
  (x.eq y).change fun i => by cases e : a i <;> cases f : b i <;> simp [e,f]

private theorem port_eval {a : ∀ x, Fin (m x) × Bool} {f : ∀ x, Logic.Word (m x)}
    (h : Fast w (fun x => List.ofFn (f x))) (p : Port w a) :
    Bit w (fun x => SignedLocal.ports (f x) (a x)) := by
  have u := get_bit (x:=f) (j:=fun x => (a x).1) h p.index
  exact equal_bits u p.sign

private def deficit (p tag a b c : Bool) : Bool :=
  if tag then Compact.fill (4 - (2*a.toNat + b.toNat + c.toNat)) p
  else Compact.fill (3 - (a.toNat + b.toNat + c.toNat)) p

private theorem deficit_eq {m : Nat} (f : Logic.Word m) (g : Latch.Signed m) (p : Bool) :
    deficit p (kind g) (SignedLocal.ports f (left g)) (SignedLocal.ports f (center g))
      (SignedLocal.ports f (right g)) = Compact.fill (required g - infl f g) p := by
  cases g <;> rfl

private theorem gate_eval {g : ∀ x, Latch.Signed (m x)} {f : ∀ x, Logic.Word (m x)}
    (h : Fast w (fun x => List.ofFn (f x))) (r : Row w g) (p : Bool) :
    Bit w (fun x => Compact.fill (required (g x) - infl (f x) (g x)) p) := by
  simp_rw [← deficit_eq]
  let a x := SignedLocal.ports (f x) (left (g x))
  let b x := SignedLocal.ports (f x) (center (g x))
  let c x := SignedLocal.ports (f x) (right (g x))
  refine bool_eval r.tag (fun t x => deficit p t (a x) (b x) (c x)) ?_
  intro t
  refine bool_eval (port_eval (f:=f) h r.gate1) (fun d x => deficit p t d (b x) (c x)) ?_
  intro d
  refine bool_eval (port_eval (f:=f) h r.gate2) (fun e x => deficit p t d e (c x)) ?_
  intro e
  exact bool_eval (port_eval (f:=f) h r.gate3) (fun u _ => deficit p t d e u)
    (fun _ => Bit.const _)

private theorem pair_eval (h : Len w m) (p : ∀ x, Logic.Pair (m x) → Bool)
    (k : ∀ t, Bit (Search.Binary.Gen.more w m) (fun x => p x.1 (x.2,t))) :
    Fast w (fun x => (Logic.pairs (m x)).map (p x)) := by
  apply Fast.change (loop h ((k true).cat (k false)))
  intro x
  simp [Logic.pairs,List.map_flatMap]

private theorem side_time : Fast encode (fun v =>
    (sideBits v.m v.G.length).map (solution v.G v.a v.b (stop v.b))) := by
  let count (v : Fixed) := v.G.length
  have d : Data (Search.Binary.Gen.more encode count) (fun x => x.1.G) :=
    ⟨raw_graph.number.lift count,raw_graph.nodes.lift count⟩
  have r := d.row (fun x => x.2) (idx encode count)
  have k := pair_eval raw_graph.number
    (fun v p => solution v.G v.a v.b (stop v.b) (.inl p))
    (fun t => gate_eval (D:=Mark count) (w:=Search.Binary.Gen.more encode count) (m:=fun x => x.1.m)
      (g:=fun x => x.1.G.get x.2) (f:=fun x => x.1.b) (raw_right.lift count) r t)
  have b := get_bit (D:=Mark Fixed.m) (x:=fun x => x.1.b) (j:=fun x => x.2) (raw_right.lift Fixed.m)
    (idx encode Fixed.m)
  have a := get_bit (D:=Mark Fixed.m) (x:=fun x => x.1.a) (j:=fun x => x.2) (raw_left.lift Fixed.m)
    (idx encode Fixed.m)
  have l := pair_eval width
    (fun v p => solution v.G v.a v.b (stop v.b) (.inr (.inl p))) (by
      intro t
      cases t
      · exact equal_bits b a
      · exact Bit.const false)
  apply Fast.change (k.cat (l.cat (Fast.const [false])))
  intro v
  simp only [sideBits,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
  rfl

private theorem stop_time : Fast encode (fun v => List.ofFn (stop v.b)) := by
  apply Fast.change ((Fast.const [false,true]).cat raw_right)
  intro v
  simp only [List.ofFn_succ]
  rfl

private theorem at_stop :
    Bit (Search.Binary.Gen.more encode (fun v => v.m+2)) (fun x => stop x.1.b x.2) :=
  get_bit (D:=Mark (fun v : Fixed => v.m+2)) (x:=fun x => stop x.1.b) (j:=fun x => x.2)
    (stop_time.lift _) (idx _ _)

private theorem register_time : Fast encode (fun v =>
    (Logic.pairs (v.m+2)).map (Logic.encode (stop v.b))) :=
  pair_eval (width.add (Len.const 2)) _ (fun t => equal_bits at_stop (Bit.const t))

private def payload (v : Fixed) (d : Bool) :=
  Compact.combine v.G v.a v.b (stop v.b) (stop v.b) (fun _ => true) (fun i => !(stop v.b i)) d

private theorem payload_time (d : Bool) :
    Fast encode (fun v => (Compact.more v.m v.G.length).map (payload v d)) := by
  have k := pair_eval (width.add (Len.const 2))
    (fun v p => if p.2 then !(stop v.b p.1) else true) (by
      intro t
      cases t
      · exact Bit.const true
      · exact Compact.Emit.flip at_stop)
  apply Fast.change (side_time.cat (side_time.cat (k.cat (Bit.const d))))
  intro v
  simp only [Compact.more,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
  rfl

private theorem payload_keep (v : Fixed) :
    payload v true = Spare.keep (spare v.m v.G.length) (finalBits v.G v.a v.b) := by
  funext i
  rcases i with _|(_|(_|⟨⟩)) <;> simp [Spare.keep,spare] <;> rfl

def phase (v : Fixed) (d : Bool) :=
   Logic.put d (stop v.b) (stop v.b) (payload v d)

theorem phase_time (d : Bool) : Fast encode (fun v =>
    (Pattern.slots (register v)).map (Pattern.value (phase v d))) := by
  apply Fast.change (((register_time.cat (Bit.const d)).cat (payload_time d)).cat register_time)
  intro v
  simp only [Pattern.slots,List.map_append,List.map_map,Function.comp_def,List.map_cons,
    List.map_nil]
  cases d <;> rfl

private def spread (v : Fixed) (d : Bool) (j : Fin (Logic.N (register v) + 16)) :=
  match Pattern.readIdx j with
  | .inl _ => d
  | .inr k => Pattern.value (phase v d) (Pattern.slotAt (register v) k)

private theorem spread_time (d : Bool) :
    Fast encode (fun v => List.ofFn (spread v d)) := by
  apply Fast.change ((phase_time d).cat (Fast.const (List.replicate 16 d)))
  intro v
  apply List.ext_getElem
  · simp [Pattern.slots_length]
  intro j h k
  by_cases p : j < Logic.N (register v)
  · have a : j < ((Pattern.slots (register v)).map (Pattern.value (phase v d))).length := by
      rw [List.length_map,Pattern.slots_length]; exact p
    rw [List.getElem_append_left a,List.getElem_map,List.getElem_ofFn]
    simp only [spread,Pattern.readIdx,p,dite_eq_left,Pattern.slotAt]
  · have a : ((Pattern.slots (register v)).map (Pattern.value (phase v d))).length ≤ j := by
      rw [List.length_map,Pattern.slots_length]; exact Nat.le_of_not_lt p
    rw [List.getElem_append_right a,List.getElem_replicate,List.getElem_ofFn]
    simp [spread,Pattern.readIdx,p]

abbrev encodeMoves {n : Nat} (r : List (Fin n)) :=
  r.flatMap fun i => Target.natural i.val

private theorem kept_moves {α : Type} (l : List α) (p : α → Bool) (g : α → Word) :
    l.flatMap (fun i => if p i then g i else []) = (l.filter p).flatMap g := by
  induction l with
  | nil => rfl
  | cons i l h => cases e : p i <;> simp [e,h]

private theorem pick_time (d : Bool) : Fast encode (fun v => encodeMoves
    ((List.finRange _).filter (fun i => spread v d i != d))) := by
  let n (v : Fixed) := Logic.N (register v)+16
  have len := (spread_time d).len.change (g:=fun v => rep (n v))
    (fun v => by simp [n])
  have read := get_bit (D:=Mark n) (x:=fun x => spread x.1 d) (j:=fun x => x.2)
    ((spread_time d).lift n) (idx encode n)
  have bit := Compact.Emit.flip (equal_bits read (Bit.const d))
  apply Fast.change (loop (a:=n) len (bit.branch (number_time (idx encode n)) (Fast.const [])))
  exact fun v => kept_moves _ (fun i => spread v d i != d) _

open Pattern in
theorem load_time : Fast encode (fun v => encodeMoves
    (changes (register v) Route.read (Route.foldedBits (register v))
      (loaded (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b)))) := by
  apply Fast.change (pick_time true)
  intro v
  unfold changes diff
  congr 2
  funext i
  rcases cover (register v) i with ⟨h,rfl⟩|⟨s,rfl⟩
  · simp [spread,flag,write,Route.set]
  cases s <;> simp [spread,coord,Route.set,write,Route.foldedBits,folded,phase,loaded,
    Logic.put,value,Pattern.physical,payload_keep,view,assemble]

open Pattern in
theorem unload_time : Fast encode (fun v => encodeMoves
    (changes (register v) Route.release (target (stop v.b) (finalBits v.G v.a v.b))
      (Route.flatBits (register v)))) := by
  apply Fast.change (pick_time false)
  intro v
  unfold changes diff
  congr 2
  funext i
  rcases cover (register v) i with ⟨h,rfl⟩|⟨s,rfl⟩
  · simp [spread,flag,write,Route.set]
  cases s <;> simp [spread,coord,Route.set,write,Route.flatBits,flat,phase,target,
    Logic.put,value,Pattern.physical,view,assemble]
  rfl

end
end Bloom.Plan.EmitPlane
