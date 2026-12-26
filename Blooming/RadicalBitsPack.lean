import Blooming.RadicalBitsStack

namespace Bloom.Search.RealSpace.Radical.Bits
namespace Wire

abbrev Tape := List Bool
def push : Nat → Nat → Tape → Tape
  | 0,_,l => l
  | n+1,v,l => decide (v%2 = 1) :: push n (v/2) l
def pop : Nat → Tape → Nat × Tape
  | 0,l => (0,l)
  | _+1,[] => (0,[])
  | n+1,b::l =>
    let z := pop n l
    (2*z.1 + if b then 1 else 0,z.2)

theorem pop_push {n v : Nat} (h : v < 2^n) (l : Tape) :
    pop n (push n v l) = (v,l) := by
  induction n generalizing v with
  | zero => rw [pow_zero] at h;rw [show v = 0 by omega];rfl
  | succ n ih =>
    rw [pow_succ] at h
    have a : v/2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
    simp only [push,pop,ih a,decide_eq_true_eq]
    split <;> congr 1 <;> omega

@[simp] theorem push_length (n v : Nat) (l : Tape) :
    (push n v l).length = n + l.length := by
  induction n generalizing v with
  | zero => simp [push]
  | succ n ih => rw [push,List.length_cons,ih];omega

def dir (p : Port) (l : Tape) : Tape :=
  match p with
  | .a => false :: false :: l
  | .b => false :: true :: l
  | .yes => true :: false :: l
  | .no => true :: true :: l
def port : Tape → Port × Tape
  | false::false::l => (.a,l)
  | false::true::l => (.b,l)
  | true::false::l => (.yes,l)
  | true::true::l => (.no,l)
  | _ => (.a,[])

@[simp] theorem port_dir (p l) : port (dir p l) = (p,l) := by cases p <;> rfl
@[simp] theorem dir_length (p l) : (dir p l).length = l.length + 2 := by cases p <;> rfl

variable (k : Nat)
def frame (z i j n t : Nat) (l : Tape) :=
  push 4 z (push (k+2) i (push (k+2) j (push (k+2) n (push (k+2) t l))))

def pack : Reg → Tape → Tape
  | .boot i => frame k 0 i 0 0 0
  | .scan i j n t => frame k 1 i j n t
  | .extra i j n t => frame k 2 i j n t
  | .cmp i j => frame k 3 i j 0 0
  | .second i j b => frame k (if b then 4 else 5) i j 0 0
  | .emit i b => frame k (if b then 6 else 7) i 0 0 0
  | .answer b => frame k (if b then 8 else 9) 0 0 0 0

def decode (i j n t : Nat) : Nat → Reg
  | 0 => .boot i
  | 1 => .scan i j n t
  | 2 => .extra i j n t
  | 3 => .cmp i j
  | 4 => .second i j true
  | 5 => .second i j false
  | 6 => .emit i true
  | 7 => .emit i false
  | 8 => .answer true
  | _ => .answer false

def unpack (l : Tape) : Reg × Tape :=
  let z := pop 4 l
  let i := pop (k+2) z.2
  let j := pop (k+2) i.2
  let n := pop (k+2) j.2
  let t := pop (k+2) n.2
  (decode i.1 j.1 n.1 t.1 z.1,t.2)

theorem unpack_frame {z i j n t : Nat} (hz : z < 16) (hi : i ≤ 2*2^k)
    (hj : j ≤ 2*2^k) (hn : n ≤ 2*2^k) (ht : t ≤ 2*2^k) (l : Tape) :
    unpack k (frame k z i j n t l) = (decode i j n t z,l) := by
  have h {a : Nat} (s : a ≤ 2*2^k) : a < 2^(k+2) := by
    have p : 0 < (2:Nat)^k := by positivity
    rw [pow_add];norm_num;omega
  simp only [unpack,frame,pop_push (n:=4) hz,pop_push (h hi),pop_push (h hj),
    pop_push (h hn),pop_push (h ht)]

theorem unpack_pack {r : Reg} (h : r.fits (2^k)) (l : Tape) :
    unpack k (pack k r l) = (r,l) := by
  cases r <;> simp only [Reg.fits] at h <;> (try cases ‹Bool›)
  all_goals
    simp only [pack]
    rw [unpack_frame k (by decide) (by omega) (by omega) (by omega) (by omega)]
    rfl

@[simp] theorem pack_length (r l) :
    (pack k r l).length = l.length + (4*(k+2)+4) := by
  cases r <;> simp only [pack,frame,push_length] <;> omega

end Wire
end Bloom.Search.RealSpace.Radical.Bits
