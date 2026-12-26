import Blooming.CompactGate
namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Complexity ConvexUnfolding
open SectionI.Reg (rep)
open SectionF.RegisteredListFold (encodeList)
open Logic (Pair)
open Digits (Column)

variable {k : Fixed → Nat}

theorem emit_map {f : ∀ x : Fixed, Fin (k x) → Column (Site x.m x.G.length)}
    (h : Len encode k)
    (emit : Printed (Search.Binary.Gen.more encode k) (fun x => f x.1 x.2)) :
    Fast encode (fun x => rows ((List.finRange (k x)).map (f x))) := by
  apply Fast.change (run h emit)
  intro x
  simp only [rows,List.map_map,Function.comp_def]

def slots (x : Fixed) := x.m + 2
def amount (x : Fixed) := x.G.length
abbrev Lane := Half Fixed Fixed.m amount
def west : Lane := ⟨fun _ => X,fun _ => A,[false],[true,true,false],fun _ _ => rfl,fun _ _ => rfl⟩
def east : Lane := ⟨fun _ => Y,fun _ => B,[true,false],[true,true,true,false],
    fun _ _ => rfl,fun _ _ => rfl⟩

theorem slot_time : Len encode slots := width.add (Len.const 2)
theorem half_time (u : Lane) :
    Fast encode (fun x => rows (side x.G x.a x.b (u.p x) (u.s x))) := by
  have one := frame (u.tagged (w:=encode))
  have two := emit_map (f:=fun x => pairCol (u.p x)) slot_time
    ((u.lift (E:=Mark slots) Sigma.fst).pair (i:=fun x => x.2) (idx encode slots))
  have dg : Data (Search.Binary.Gen.more encode amount) (fun x => x.1.G) :=
    ⟨raw_graph.number.lift _,raw_graph.nodes.lift _⟩
  have sig := dg.row (fun x => x.2) (idx encode amount)
  have three := emit_map (f:=fun x j => gateCol (u.p x) (u.s x) j (x.G.get j))
    raw_graph.number ((u.lift (E:=Mark amount) Sigma.fst).gate
      (j:=fun x => x.2) (idx encode amount) sig)
  have four := emit_map (f:=fun x => pinCol (u.p x) (u.s x) false x.a)
    width ((u.lift (E:=Mark Fixed.m) Sigma.fst).endpoint
      (j:=fun x => x.2) (a:=fun x => x.1.a) (idx encode _) (raw_left.lift _) false)
  have five := emit_map (f:=fun x => pinCol (u.p x) (u.s x) true x.b)
    width ((u.lift (E:=Mark Fixed.m) Sigma.fst).endpoint
      (j:=fun x => x.2) (a:=fun x => x.1.b) (idx encode _) (raw_right.lift _) true)
  apply Fast.change ((((one.cat two).cat three).cat four).cat five)
  intro x
  simp only [side,rows_append]
  rfl

theorem compare_time :
    Fast encode (fun x => rows ((List.finRange (x.m+2)).map
      (fun i => agreement (n:=x.G.length) i))) := by
  apply emit_map slot_time
  let w := Search.Binary.Gen.more encode slots
  let t (x : Mark slots) := x.2
  let m (x : Mark slots) := x.1.m
  let n (x : Mark slots) := x.1.G.length
  have left : Label w (n:=n) (m:=m) (fun x => X (t x,true)) :=
    (Fast.const [false,true]).cat (idx encode slots)
  have right : Label w (n:=n) (m:=m) (fun x => Y (t x,true)) :=
    (Fast.const [true,false,true]).cat (idx encode slots)
  have eq : Label w (n:=n) (m:=m) (fun x => R (t x)) :=
    (Fast.const [true,true,true,true,false,false]).cat (idx encode slots)
  have half : Label w (n:=n) (m:=m) (fun x => H (t x)) :=
    (Fast.const [true,true,true,true,false,true]).cat (idx encode slots)
  exact (left.pre (right.pre (eq.pre (half.pre half.one)))).mk 3

theorem top_time : Fast encode (fun x => printCol (top x.m x.G.length)) := by
  have r := run slot_time ((Fast.const [true,true,true,true,false,false]).cat
    (idx encode slots))
  have f : Label encode (fun x => F x.m x.G.length) := Fast.const [true,true,true,true,true]
  have o : Labels encode (fun x => (List.finRange (x.m+2)).map (R (n:=x.G.length))) := by
    apply Fast.change r
    intro x
    rw [order,List.map_map]
    rfl
  exact slot_time.pair (f.pre o)

theorem print_time :
    Fast encode (fun x => rows (table x.G x.a x.b)) := by
  apply Fast.change ((((half_time west).cat (half_time east)).cat compare_time).cat (frame top_time))
  intro x
  simp only [table,low,rows_append]
  rfl

end Bloom.Compact.Emit
