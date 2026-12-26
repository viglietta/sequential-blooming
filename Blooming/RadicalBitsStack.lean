import Blooming.RadicalBitsScan

namespace Bloom.Search.RealSpace.Radical.Bits

abbrev Stack := List (Port × Reg)
abbrev State := Reg × Stack
abbrev Result := Sum Bool State
variable (w : Nat) (root : Expr)

def locate : Stack → Expr
  | [] => root
  | (p,_)::l => child (locate l) p

def reply : Stack → Bool → Result
  | [],b => .inl b
  | (_,r)::l,b =>
    match step w (locate root l) r with
    | .ask _ _ k => .inr (k b,l)
    | _ => .inl false

def tick (s : State) : Result :=
  match step w (locate root s.2) s.1 with
  | .stop b => reply w root s.2 b
  | .go r => .inr (r,s.2)
  | .ask p i _ => .inr (.boot i,(p,s.1)::s.2)

def Fits (limit : Nat) (s : State) :=
  s.2.length ≤ limit ∧ s.1.fits w ∧ ∀ x ∈ s.2, x.2.fits w

inductive Flight (limit : Nat) : State → Result → Prop
  | last {s} : Fits w limit s → Flight limit s (tick w root s)
  | next {s y z} : Fits w limit s → tick w root s = .inr y →
      Flight limit y z → Flight limit s z

variable {w root} {d limit : Nat} {r : Reg} {s t : State} {u : Result}

theorem Flight.trans (a : Flight w root limit s (.inr t)) (b : Flight w root limit t u) :
    Flight w root limit s u := by
  generalize e : (Sum.inr t : Result) = z at a
  induction a with
  | last h => exact .next h e.symm b
  | next h p _ ih => exact .next h p (ih e)

theorem Run.flight {a : Expr} {b : Bool} (h : Run w d a r b) (l : Stack)
    (e : locate root l = a) (n : l.length + d ≤ limit) (f : ∀ x ∈ l, x.2.fits w) :
    Flight w root limit (r,l) (reply w root l b) := by
  induction h generalizing l with
  | @stop d a r b fits done =>
    have last := Flight.last (root:=root) (s:=(r,l))
      (show Fits w limit (r,l) from ⟨by simpa using (Nat.le_of_add_right_le n),fits,f⟩)
    simpa only [tick,e,done] using last
  | go fits go _ ih =>
    exact .next ⟨Nat.le_of_add_right_le n,fits,f⟩ (by simp only [tick,e,go]) (ih l e n f)
  | @ask d a r p i k v b fits ask _ _ down up =>
    have sub := down ((p,r)::l) (by simp only [locate,e])
      (by simp only [List.length_cons];omega) (by
        intro x h
        rcases List.mem_cons.mp h with rfl|m
        · exact fits
        · exact f _ m)
    simp only [reply,e,ask] at sub
    exact .next ⟨Nat.le_of_add_right_le n,fits,f⟩ (by simp only [tick,e,ask])
      (sub.trans (up l e n f))

theorem boot {a : Expr} {b : Bool} {i : Nat} (h : Run w d a (.boot i) b) :
    Flight w a d (.boot i,[]) (.inl b) :=
  h.flight [] rfl (by simp) (by simp)

end Bloom.Search.RealSpace.Radical.Bits
