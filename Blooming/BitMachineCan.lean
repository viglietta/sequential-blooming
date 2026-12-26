import Blooming.BitMachineAgree

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)

namespace Can
variable {X Y : Type} {w : X → Word} {v : Y → Word} {p q : X → Prop}

theorem change (h : Can w p) (e : ∀ x, p x ↔ q x) : Can w q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

theorem map {L : Complexity.Language} (h : TapeSpace.InPSPACE L)
    {g : X → Word} (a : Fast w g) (e : ∀ x, L (g x) ↔ p x) : Can w p := by
  obtain ⟨r⟩ := Alternatives.exists_routine h
  obtain ⟨f,t,s⟩ := a
  obtain ⟨d,j,le⟩ := polyTime_output_length t
  have space : TapeSpace.InPSPACE (fun z => r.answer (f z) = true) := by
    apply Cycle.space (r.init_time.comp t) r.step_time
      ((PolynomialBound.power r.c r.k).comp (PolynomialBound.power d j))
    intro z
    exact Plan.larger (r.trace _) (powerBound_mono _ _ (le _))
  exact ⟨_,space,fun x => (r.spec _).trans (by rw [s];exact e x)⟩

theorem via (h : Can w p) (f : Y → X) (g : Fast v (fun y => w (f y))) :
    Can v (fun y => p (f y)) := by
  obtain ⟨L,s,e⟩ := h
  exact map s g (fun y => e _)

theorem bit {b : X → Bool} (h : Bit w b) : Can w (fun x => b x = true) := by
  obtain ⟨f,t,g⟩ := h
  have r : Service w b :=
    ⟨fun z => false :: (f z).take 1,fun z => true :: z.tail,
      cat_poly (const_poly [false]) (take_poly t (const_poly [false])),
      cat_poly (const_poly [true]) (show PolyTime (fun z : Word => z.tail) from by
        refine polyTime_congr (fun z => ?_) (drop_poly polyTime_id (const_poly [true]))
        cases z <;> rfl),fun _ => 2,PolynomialBound.constant _,
      fun x => .finish (by simp [g]) (by rw [g];rfl)⟩
  exact service r

theorem const (p : Prop) : Can w (fun _ => p) := by
  classical
  exact (bit (Bit.const (decide p))).change (fun _ => by simp)

def flip (f : Word → Word) (z : Word) :=
  if (f z).headD false then
    if ((f z).drop 1).headD false then [true,false] else [true,true]
  else f z

theorem flip_time {f : Word → Word} (h : PolyTime f) : PolyTime (flip f) :=
  cond_poly h (cond_poly (drop_poly h (const_poly [true]))
    (const_poly [true,false]) (const_poly [true,true])) h

theorem flip_trace {f : Word → Word} {a x b} (h : Cycle.Trace f a x b) :
    Cycle.Trace (flip f) a x (!b) := by
  induction h with
  | @finish _ b sm e => exact .finish sm (by rw [flip,e];cases b <;> rfl)
  | next sm e _ ih => exact .next sm (by rw [flip,e];rfl) ih

theorem not (h : Can w p) : Can w (fun x => ¬ p x) := by
  obtain ⟨L,s,e⟩ := h
  obtain ⟨r⟩ := Alternatives.exists_routine s
  have u := Cycle.space (L:=fun w => !(r.answer w)) r.init_time (flip_time r.step_time)
    (PolynomialBound.power r.c r.k) (fun z => flip_trace (r.trace z))
  refine ⟨_,u,fun x => ?_⟩
  dsimp only
  rw [← e,← r.spec]
  cases r.answer (w x) <;> decide

theorem accept_iff {L : Complexity.Language} (xs : List Word) :
    Alternatives.Accept L false (pack xs) ↔ ∃ x ∈ xs, L x := by
  simp only [Alternatives.Accept,pack_inj.eq_iff,Bool.false_eq_true,false_or,exists_eq_left]

def chunk (a : Word) := true :: pairWords a []

def batchItem (z : Word) := chunk (pairWords (firstWord z) (secondWord z))

theorem batchItem_fast : PolyTime batchItem :=
  cat_poly (const_poly [true]) (pair_poly (pair_poly firstWord_polyTime secondWord_polyTime)
    (const_poly []))

theorem batch_fast {f : X → List Word} (h : Fast w (fun a => encodeList (f a))) :
    Fast w (fun a => pack ((f a).map (pairWords (w a)))) := by
  obtain ⟨r,t,e⟩ := h
  refine ⟨_,Emit.concat_poly batchItem_fast polyTime_id t,?_⟩
  intro a
  rw [Emit.concat_spec _ _ _ _ _ (e a)]
  dsimp only
  generalize f a = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,List.map_cons,pack,ih,batchItem,firstWord_pair,secondWord_pair]
    simp [chunk,pairWords]

theorem any {n : X → Nat} {tag : (x : X) → Fin (n x) → Word}
    {f : ((x : X) × Fin (n x)) → Prop}
    (gen : Fast w (fun x => encodeList ((List.finRange (n x)).map (tag x))))
    (h : Can (fun a : (x : X) × Fin (n x) => pairWords (w a.1) (tag a.1 a.2)) f) :
    Can w (fun x => ∃ i, f ⟨x,i⟩) := by
  obtain ⟨L,s,e⟩ := h
  apply map (Alternatives.closed s) (batch_fast gen)
  intro x
  rw [accept_iff]
  simp only [List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,h⟩
    exact ⟨i,(e ⟨x,i⟩).mp h⟩
  rintro ⟨i,g⟩
  exact ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,(e ⟨x,i⟩).mpr g⟩

end Can
end Bloom.Search.Binary.Turn
