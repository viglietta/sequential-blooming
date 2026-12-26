import Blooming.BitMachineProgram

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

theorem route_cons (p : Port) (l : List Port) :
    route (p::l) = Wire.dir p [] ++ route l := by rw [route,List.flatMap_cons,route]

theorem route_length (p : Port) (l : List Port) :
    (route (p::l)).length = (route l).length + 2 := by
  rw [route_cons,List.length_append,Wire.dir_length,List.length_nil];omega

theorem push_length (k : Nat) (q : Bool → Reg) (t : Word) :
    (push k q t).length = t.length + (42*k+159) := by
  simp only [push,pairWords_length,pack_length]
  omega

theorem frame_length (k : Nat) (w l t : Word) (r : Reg) :
    (frame w l (pack k r) t).length = 2*w.length + 14*k + 56 + 2*l.length + t.length := by
  simp only [frame,List.length_cons,pairWords_length,pack_length]
  omega

def bill (n k d : Nat) := 2*n + 14*k + 56 + d*(42*k+163)

theorem act_ok (root : Expr) (l : List Port) (w : Nat) (r : Reg) :
    act w r (lookup root l (index r)) = step w (follow root l) r := by
  rw [lookup]
  cases follow root l <;> cases r <;> try rfl
  all_goals rename_i j;cases j <;> rfl

inductive Rest (f : Word → Word) (limit : Nat) : Word → Bool → Prop
| last (b) : Rest f limit [true,b] b
| next {w b} : Cycle.Trace f limit (false::w) b → Rest f limit (false::w) b

variable {f width look : Word → Word} {w v : Word} {limit d : Nat} {b ans : Bool}

theorem restart (small : (false::v).length ≤ limit) (h : Rest f limit (f (false::v)) b) :
    Cycle.Trace f limit (false::v) b := by
  generalize e : f (false::v) = z at h
  cases h with
  | last => exact .finish small e
  | next q => exact .next small e q

theorem restart_frame {a p c t : Word} (small : (frame a p c t).length ≤ limit)
    (h : Rest f limit (f (frame a p c t)) b) : Cycle.Trace f limit (frame a p c t) b :=
  restart small h

theorem simulate {root e : Expr} {r : Reg}
    (get : Reads look w (lookup root))
    (run : Run (2^(width w).length) d e r b)
    (l : List Port) (t : Word) (here : follow root l = e)
    (fit : bill w.length (width w).length d + 2*(route l).length + t.length ≤ limit)
    (rest : Rest (update width look) limit (resume w (route l) t b) ans) :
    Cycle.Trace (update width look) limit
      (frame w (route l) (pack (width w).length r) t) ans := by
  induction run generalizing l t with
  | @stop d e r b small out =>
    apply restart_frame
    · rw [frame_length]
      unfold bill at fit
      omega
    · rw [update_frame,active_ok get l small,act_ok,here,out,launch]
      exact rest
  | @go d e r q b small go _ ih =>
    apply restart_frame
    · rw [frame_length]
      unfold bill at fit
      omega
    · rw [update_frame,active_ok get l small,act_ok,here,go,launch]
      exact .next (ih l t here fit rest)
  | @ask d e r p i q v b small ask _ _ down up =>
    apply restart_frame
    · rw [frame_length]
      unfold bill at fit
      omega
    · rw [update_frame,active_ok get l small,act_ok,here,ask,launch,← route_cons]
      apply Rest.next
      refine down (p::l) (push (width w).length q t) (by rw [follow,here]) ?_ ?_
      · rw [push_length,route_length]
        unfold bill at fit ⊢
        rw [Nat.succ_mul d] at fit
        omega
      · rw [route_cons,resume_push]
        exact .next (up l t here fit rest)

theorem initial_trace {root : Expr} (get : Reads look w (lookup root))
    (run : Run (2^(width w).length) d root (.boot 0) b)
    (fit : bill w.length (width w).length d ≤ limit) :
    Cycle.Trace (update width look) limit (setup width w) b :=
  simulate get run [] [] rfl (by simpa [route] using fit) (.last b)

end Bloom.Search.RealSpace.Radical.Bits.Machine
