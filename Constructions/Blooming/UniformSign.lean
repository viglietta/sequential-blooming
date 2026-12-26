import Blooming.UniformSignData

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

open scoped Classical
noncomputable section
variable {X : Type} {w : X → Word} {x : X → K} {l : X → List ℚ}

structure Reader (l : X → List ℚ) where
  arg : Ask X
  levels : Stages
  fixed : levels.map Prod.fst = (load (l arg.source)).map Prod.fst

namespace Reader

def origin (l : X → List ℚ) (a : Ask X) : Reader l :=
  ⟨⟨a.source,[],a.index⟩,load (l a.source),rfl⟩

def cursor (x : X → K) (a : Reader l) := point (x a.arg.source) a.arg.atNode

def tree (x : X → K) (a : Reader l) := stack a.levels (embed (cursor x a))

def pack (w : X → Word) (a : Reader l) :=
  pairWords (input w a.arg) (stripe (keys (Controller.value a.arg.index) a.levels))

def change (x : X → K) (a : Reader l) (p : Option Port) : Reader l :=
  let j := wind a.levels (embed (cursor x a)) p
  ⟨⟨a.arg.source,j.1.toList ++ a.arg.atNode,a.arg.index⟩,j.2,
    (wind_params _ _ _).1.trans a.fixed⟩

theorem idle (x : X → K) (a : Reader l) : change x a none = a := by
  simp [change,wind_none]

theorem changed (x : X → K) (a : Reader l) (p : Port) :
    tree x (change x a (some p)) = Tree.down 0 (tree x a) p := by
  apply Eq.trans _ (wind_ok a.levels (embed (cursor x a)) (some p))
  simp only [tree,cursor,change]
  generalize wind _ _ _ = r
  cases r.1 with
  | none => rfl
  | some t =>
    change stack r.2 (embed (childK (point (x a.arg.source) a.arg.atNode) t)) =
      stack r.2 (Tree.down 0 (embed (point (x a.arg.source) a.arg.atNode)) t)
    cases point (x a.arg.source) a.arg.atNode <;> cases t <;> rfl

theorem growth (w : X → Word) (x : X → K) (a : Reader l) (p : Option Port) :
    (pack w (change x a p)).length ≤ (pack w a).length + 8 := by
  simp only [pack,input,keys,change,pairWords_length,stripe_length,List.length_map,
    route_size,List.length_append,(wind_params _ _ _).2]
  generalize wind _ _ _ = r
  have e : r.1.toList.length ≤ 1 := by cases r.1 <;> simp
  omega

theorem stampAt {Y : Type} {v : Y → Word} {r : Y → Reader l}
    (h : Local w x) (d : Dictionary w l)
    (a : Fast v (fun y => pack w (r y))) :
    Knows v (fun y => chip (Controller.value (r y).arg.index) (tree x (r y))) ∧
    ∀ {p : Y → Option Port}, Knows v p →
    Knows v (fun y => (wind (r y).levels (embed (cursor x (r y))) (p y)).1) ∧
    Stream v (fun y => keys (Controller.value (r y).arg.index)
      (wind (r y).levels (embed (cursor x (r y))) (p y)).2) := by
  have u := first (first a)
  have c : Fast v (fun y => token (cursor x (r y))) :=
    Fast.via h (fun y : Y => ((r y).arg.source,(r y).arg.atNode))
      (u.pair (first (second (first a))))
  have v' := second (second (first a))
  have e := taps_read c v' (Fast.via d (fun y : Y => (r y).arg.source) u)
  have k : Stream v (fun y => taps (Controller.value (r y).arg.index)
      (embed (cursor x (r y))).head (r y).levels) :=
    Fast.change e (fun y => by dsimp only [taps];rw [(r y).fixed])
  exact scan_stages (chip_read c v') k (second a)

theorem change_time (h : Local w x) (d : Dictionary w l) :
    Fast (supply (pack (l:=l) w)) (fun t => pack w (change x t.1 t.2)) := by
  have z := Fast.self (supply (pack (l:=l) w))
  have a := first z
  have c := (stampAt (r:=Prod.fst) h d a).2 (second z)
  exact ((first (first a)).pair ((route_push (first (second (first a))) c.1).pair
    (second (second (first a))))).pair c.2

def followCode (x : X → K) (l : X → List ℚ) (a : Ask X) :=
  readPath (fun b p => change x b (some p)) (origin l a) a.atNode

theorem run_ok (x : X → K) (l : X → List ℚ) (a : Ask X) :
    tree x (followCode x l a) =
      rational (subcode (Machine.program (x a.source) (l a.source)) a.atNode) ∧
    (followCode x l a).arg.index = a.index := by
  rcases a with ⟨a,j,b⟩
  induction j with
  | nil => exact ⟨stack_code ..,rfl⟩
  | cons p j ih =>
    refine ⟨(changed x (followCode x l ⟨a,j,b⟩) p).trans ?_,ih.2⟩
    rw [ih.1,rational_down]
    rfl

theorem run_time (h : Local w x) (d : Dictionary w l) :
    Fast (input w) (fun a => pack w (followCode x l a)) := by
  have e := Fast.self (input w)
  have s := first e
  have k := second (second e)
  have a : Fast (input w) (fun a => pack w (origin l a)) :=
    (s.pair ((Fast.const []).pair k)).pair
      (keys_read (Fast.via d Ask.source s) (fun a => Controller.value a.index))
  exact walk (idle x) (change_time h d) _ (growth w x) (first (second e)) a

end Reader

theorem readable (h : Local w x) (d : Dictionary w l) :
    Readable w (fun a => Machine.program (x a) (l a)) := by
  have a := Reader.run_time h d
  have k := (Reader.stampAt h d a).1
  apply Fast.change (changeTag k summary)
  intro y
  dsimp only
  rw [(Reader.run_ok x l y).1,(Reader.run_ok x l y).2,chip,rational_shape]

theorem Scalar.service (h : Scalar w x l) (t : Ordering) :
    Nonempty (Machine.Service w (fun a => decide ((x a).sign = t))) :=
  Machine.radical_service t (readable h.localK h.dict) h.cover h.compact

theorem Scalar.space {x : Word → K} {l : Word → List ℚ}
    (h : Scalar id x l) (t : Ordering) :
    TapeSpace.InPSPACE (fun w => Machine.Holds t (x w)) :=
  Machine.radical_space t (readable h.localK h.dict) h.cover h.compact

end
end Bloom.Search.RealSpace.Radical.Uniform
