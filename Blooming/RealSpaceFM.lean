import Blooming.RealSpaceLine

namespace Bloom.Search.RealSpace
open Spatial

inductive Check where | zero | pos | neg

def Check.run : Check → ℝ → Prop
  | .zero => (· = 0)
  | .pos => (0 < ·)
  | .neg => (· < 0)

structure Row where
  gate : List (Check × P)
  strict : Bool
  form : Form

namespace Row

def live (a : Row) (t : Time) : Prop :=
  ∀ g ∈ a.gate, g.1.run (g.2.val t)

def holds (a : Row) (t : Time) (v : V) :=
  a.live t → Good a.strict (a.form.val t v)

def Bound (a : Row) (k : Nat) :=
  a.form.Bound k ∧ ∀ g ∈ a.gate, g.2.deg ≤ k

def vanish (a : Row) : Row :=
  ⟨(.zero,a.form.a) :: a.gate,a.strict,a.form.drop⟩

def combine (a b : Row) : Row :=
  ⟨(.pos,a.form.a) :: (.neg,b.form.a) :: (a.gate ++ b.gate),
    a.strict || b.strict,
    (b.form.drop.mul a.form.a).sub (a.form.drop.mul b.form.a)⟩
end Row

def Accept (xs : List Row) (t : Time) (v : V) := ∀ a ∈ xs, a.holds t v
def Bound (xs : List Row) (k : Nat) := ∀ a ∈ xs, a.Bound k

def eliminate (xs : List Row) := xs.map Row.vanish ++
  xs.flatMap (fun a => xs.map (Row.combine a))
def reduce (xs : List Row) := eliminate (eliminate (eliminate xs))

theorem eliminate_ok (xs : List Row) (t : Time) (v : V) :
    Accept (eliminate xs) t v ↔ ∃ x, Accept xs t (x,v.1,v.2.1) := by
  have h := line xs (fun a => a.live t) Row.strict (fun a => a.form.a.val t)
    (fun a => a.form.drop.val t v)
  simp only [Accept,Row.holds,Form.peel (v:=v)]
  rw [h]
  simp only [eliminate,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    Row.combine,Row.vanish,Row.live,List.forall_mem_cons,Check.run,Form.val_sub,Form.val_mul]
  constructor
  · rintro ⟨x,y⟩
    exact ⟨fun i hi ai e => x i hi ⟨e,ai⟩,
      fun i hi j hj ai aj pi nj => y i hi j hj ⟨pi,nj,ai,aj⟩⟩
  rintro ⟨x,y⟩
  exact ⟨fun i hi p => x i hi p.2 p.1,
    fun i hi j hj p => y i hi j hj p.2.2.1 p.2.2.2 p.1 p.2.1⟩

theorem reduce_ok (xs : List Row) (t : Time) :
    Accept (reduce xs) t 0 ↔ ∃ v, Accept xs t v := by
  simp only [reduce,eliminate_ok]
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨(c,b,a),h⟩
  rintro ⟨⟨a,b,c⟩,h⟩
  exact ⟨c,b,a,h⟩

theorem Bound.step {xs : List Row} {k : Nat} (d : Bound xs k) :
    Bound (eliminate xs) (k+k) := by
  simp only [Bound,eliminate,List.forall_mem_append,List.forall_mem_map,
    List.forall_mem_flatMap]
  constructor
  · intro a ha
    have b := d a ha
    refine ⟨b.1.drop.up (by omega),?_⟩
    simp only [Row.vanish,List.forall_mem_cons]
    exact ⟨le_trans b.1.1 (by omega),fun g h => le_trans (b.2 g h) (by omega)⟩
  intro a ha b hb
  have p := d a ha
  have q := d b hb
  refine ⟨(q.1.drop.mul p.1.1 le_rfl).sub (p.1.drop.mul q.1.1 le_rfl),?_⟩
  simp only [Row.combine,List.forall_mem_cons,List.forall_mem_append]
  exact ⟨le_trans p.1.1 (by omega),le_trans q.1.1 (by omega),
    fun g h => le_trans (p.2 g h) (by omega),fun g h => le_trans (q.2 g h) (by omega)⟩

theorem Bound.project {xs : List Row} (d : Bound xs 2) : Bound (reduce xs) 16 :=
  d.step.step.step

def width (n : Nat) := n+n*n

theorem length_step (xs : List Row) : (eliminate xs).length = width xs.length := by
  have len (ys : List Row) :
      (ys.flatMap fun a => xs.map (Row.combine a)).length = ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,
        Nat.add_mul,Nat.one_mul]
      omega
  rw [eliminate,List.length_append,List.length_map,len,width]

theorem length_reduce (xs : List Row) :
    (reduce xs).length = width (width (width xs.length)) := by
  simp only [reduce,length_step]

end Bloom.Search.RealSpace
