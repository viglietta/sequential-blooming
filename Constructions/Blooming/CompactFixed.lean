import Blooming.CompactRead
import Blooming.Compact

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Bridge Complexity ConvexUnfolding
open SectionE.RegisteredPairMaps
open SingleCut.Marked (valid)

structure Fixed where
  m : Nat
  G : Net m
  a : Logic.Word m
  b : Logic.Word m
  ha : valid G a
  hb : valid G b

def encode (d : Fixed) : Word :=
  pairWords (List.ofFn d.a) (pairWords (List.ofFn d.b)
    (NCLWord.unary d.G.length ++ d.G.flatMap NCLWord.node))

def original (d : NCLWord.Input) := NCLWord.encode d.2
def fixed (d : NCLWord.Input) : Fixed :=
  ⟨d.1+2,Latch.net d.2,Latch.entry d.2,Latch.exit d.2,Latch.entry_ok d.2,Latch.exit_ok d.2⟩
def word (d : NCLWord.Input) := List.ofFn d.2.start

theorem get_bit {D : Type} {n : D → Nat} {w : D → Word}
    {x : ∀ d, Logic.Word (n d)} {j : ∀ d, Fin (n d)}
    (b : Fast w (fun d => List.ofFn (x d))) (i : Len w (fun d => (j d).val)) :
    Bit w (fun d => x d (j d)) := by
  apply Fast.change ((b.drop i).take (Len.const 1))
  intro d
  have u : (j d).val < (List.ofFn (x d)).length := by
    rw [List.length_ofFn]
    exact (j d).isLt
  simp only [List.drop_eq_getElem_cons u,List.take_succ_cons,List.take_zero]
  simp

theorem flip {D : Type} {w : D → Word} {u : D → Bool} (b : Bit w u) :
    Bit w (fun x => !(u x)) :=
  (b.branch (Fast.const [false]) (Fast.const [true])).change fun x => by
    cases e : u x <;> simp [e]

theorem start : Fast original word :=
  ⟨_,firstWord_polyTime,fun _ => firstWord_pair _ _⟩

theorem tails : Fast original (fun i => NCLWord.unary i.2.marked.val ++
    (NCLWord.unary i.2.nodes.length ++ i.2.nodes.flatMap NCLWord.node)) :=
  ⟨_,secondWord_polyTime,fun _ => secondWord_pair _ _⟩

theorem mark : Len original (fun i => i.2.marked.val) := start_length tails

theorem data : Data original (fun i => i.2.nodes) :=
  ⟨start_length (suffix tails),suffix (suffix tails)⟩

theorem guard : Fast original (fun i => NCLWord.node (Latch.guard i.2)) := by
  have x := flip (get_bit (x:=fun d : NCLWord.Input => d.2.start)
    (j:=fun d => d.2.marked) start mark)
  exact (Fast.const [false,true,false,false,true,false]).cat
    (x.cat (mark.add (Len.const 2)).code)

theorem nodes : Fast original (fun i => (Latch.net i.2).flatMap NCLWord.node) := by
  have s : Fast original (fun i => NCLWord.node (Latch.forbid i.1)) :=
    Fast.const [false,false,false,true,true,false,true,true,false]
  exact s.cat (guard.cat data.shifted)

theorem transducer : Fast original (fun i => encode (fixed i)) := by
  have head (b : Bool) := (Fast.const [b,b]).cat start
  have count : Len original (fun i => (Latch.net i.2).length) :=
    (data.number.add (Len.const 2)).change (fun i => by simp [Latch.length])
  apply Fast.change ((head false).pair ((head true).pair (count.code.cat nodes)))
  intro i
  simp [encode,fixed,Latch.entry,Latch.exit,Compact.word,List.ofFn_succ,word]
  rfl

def register (d : Fixed) := test d.G d.a d.b

theorem signed_source (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → Fixed, PolyTime (fun w => encode (i w)) ∧
      ∀ w, A w ↔ Puzzle (register (i w)) := by
  obtain ⟨f,time,e⟩ := Latch.signed_source A h
  obtain ⟨g,t,ok⟩ := transducer
  exact ⟨fixed ∘ f,polyTime_congr (fun w => ok (f w)) (t.comp time),e⟩

theorem unique : Function.Injective encode := by
  rintro ⟨m,G,a,b,ha,hb⟩ ⟨n,F,c,d,hc,hd⟩ e
  have p := congrArg firstWord e
  have q := congrArg secondWord e
  simp only [encode,firstWord_pair,secondWord_pair] at p q
  have l := congrArg List.length p
  simp only [List.length_ofFn] at l
  subst n
  have v := congrArg firstWord q
  have w := congrArg secondWord q
  simp only [firstWord_pair,secondWord_pair] at v w
  have u : a = c := by
    funext i
    have h := congrArg (fun s : List Bool => s[i.val]?) p
    simpa [List.getElem?_ofFn,i.isLt] using h
  have y : b = d := by
    funext i
    have h := congrArg (fun s : List Bool => s[i.val]?) v
    simpa [List.getElem?_ofFn,i.isLt] using h
  have r := congrArg NCLWord.readNat w
  simp only [NCLWord.unary_roundtrip,Option.some.injEq,Prod.mk.injEq] at r
  have h := NCLWord.nodes_roundtrip G
  rw [r.1,r.2,NCLWord.nodes_roundtrip] at h
  have same : F = G := congrArg Prod.fst (Option.some.inj h)
  subst c d F
  rfl

def accepts (w : Word) := ∃ i : Fixed, encode i = w ∧ SingleCut.Reach (reversal i.G) i.a i.b

theorem hard (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ g : Word → Word, PolyTime g ∧ ∀ w, A w ↔ accepts (g w) := by
  obtain ⟨i,time,e⟩ := signed_source A h
  refine ⟨_,time,fun w => ?_⟩
  rw [e,register,← reach_iff _ _ _ (i w).ha (i w).hb]
  constructor
  · exact fun p => ⟨_,rfl,p⟩
  rintro ⟨j,eq,p⟩
  exact unique eq ▸ p

end Bloom.Compact.Emit
