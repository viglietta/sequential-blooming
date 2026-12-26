import Blooming.RadicalBitsPack
import Blooming.RadicalBitsBounds

namespace Bloom.Search.RealSpace.Radical.Bits
namespace Wire

variable (k : Nat)
def send : Stack → Tape
  | [] => []
  | (p,r)::s => dir p (pack k r (send s))

def read : Nat → Tape → Stack
  | 0,_ | _+1,[] => []
  | d+1,b::l =>
    let p := port (b::l)
    let r := unpack k p.2
    (p.1,r.1) :: read d r.2

def write (s : State) : Tape := pack k s.1 (send k s.2)
def parse (d : Nat) (l : Tape) : State :=
  let r := unpack k l
  (r.1,read k d r.2)

def size (k d : Nat) := (d+1) * (4*(k+2)+6)

variable {d : Nat} {s : State}

theorem send_length (l : Stack) :
    (send k l).length = l.length * (4*(k+2)+6) := by
  induction l with
  | nil => simp [send]
  | cons a l ih =>
    rcases a with ⟨p,r⟩
    rw [send,dir_length,pack_length,ih,List.length_cons,Nat.succ_mul l.length]
    omega

theorem write_bound (f : Fits (2^k) d s) : (write k s).length ≤ size k d := by
  have h := Nat.mul_le_mul_right (4*(k+2)+6) f.1
  rw [write,pack_length,send_length,size,Nat.succ_mul d]
  omega

theorem read_send {l : Stack} (h : l.length ≤ d) (ok : ∀ x ∈ l, x.2.fits (2^k)) :
    read k d (send k l) = l := by
  induction l generalizing d with
  | nil => cases d <;> rfl
  | cons x l ih =>
    rcases x with ⟨p,r⟩
    cases d with
    | zero => simp at h
    | succ d =>
      have h' : r.fits (2^k) := ok (p,r) List.mem_cons_self
      have e := ih (d:=d) (by simpa using h) (fun x hx => ok x (List.mem_cons_of_mem _ hx))
      cases p <;> simp only [send,dir,read,port,unpack_pack k h',e]

theorem parse_write (f : Fits (2^k) d s) : parse k d (write k s) = s := by
  simp only [parse,write,unpack_pack k f.2.1,read_send k f.1 f.2.2]

def update (limit : Nat) (root : Expr) (l : Tape) : Sum Bool Tape :=
  (tick (2^k) root (parse k limit l)).map id (write k)

inductive Trace (next : Tape → Sum Bool Tape) (space : Nat) : Tape → Bool → Prop
  | done {l : Tape} {b} : l.length ≤ space → next l = .inl b → Trace next space l b
  | more {l : Tape} {z b} : l.length ≤ space → next l = .inr z → Trace next space z b →
      Trace next space l b

theorem simulate {root : Expr} {b : Bool} (h : Flight (2^k) root d s (.inl b)) :
    Trace (update k d root) (size k d) (write k s) b := by
  generalize e : (Sum.inl b : Result) = z at h
  induction h with
  | last f =>
    exact .done (write_bound k f) (by rw [update,parse_write k f,← e];rfl)
  | next f p _ ih =>
    exact .more (write_bound k f) (by rw [update,parse_write k f,p];rfl) (ih e)

theorem execute {root : Expr} {u i : Nat} (h : Low u d root)
    (w : 0 < u) (hi : i < 2^(u+d)) :
    Trace (update (u+d) d root) (size (u+d) d) (write (u+d) (.boot i,[]))
      (root.val.testBit i) :=
  simulate _ (boot (ready (h.1.bound h.2) (Nat.one_lt_two_pow (by omega)) h.2 i hi))

end Wire
end Bloom.Search.RealSpace.Radical.Bits
