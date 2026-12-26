import Blooming.OnceLogicOrder

namespace Bloom.Results
open Spatial Spatial.Solid Dilate
open Search (Mode legal)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

variable {n : Nat} {d : Solid n} {s t v : Setting n} {i : Fin n}
variable {next : Option (Fin n)} {length stops : Nat}

def between (a b x : Time) :=
  (a.val ≤ x.val ∧ x.val ≤ b.val) ∨ (b.val ≤ x.val ∧ x.val ≤ a.val)

def clearTurn (d : Solid n) (s t : Setting n) (i : Fin n) :=
  (∀ j, j ≠ i → s j = t j) ∧
  ∀ x, between (s i) (t i) x → d.motion.Clear (put s i x)

def interruption (u : Time) (i : Fin n) (next : Option (Fin n)) : Nat :=
  if u = time.start ∨ u = time.finish ∨ next = some i then 0 else 1

inductive Moves (d : Solid n) : Setting n → Setting n → Option (Fin n) → Nat → Nat → Prop
  | done (s : Setting n) : Moves d s s none 0 0
  | step {s t v : Setting n} {i : Fin n} {next : Option (Fin n)} {l k : Nat} (change : s i ≠ t i) (clear : clearTurn d s t i)
      (tail : Moves d t v next l k) :
      Moves d s v (some i) (l+1) (k + interruption (t i) i next)

def sequential (d : Solid n) (moves interruptions : Nat) :=
  ∃ first, Moves d (time.rest (folded n)) (time.rest (flat n)) first moves interruptions

def uninterrupted (d : Solid n) (mode : Mode) (moves : Nat) :=
  Count (Motion.Arc (legal d mode)) (fun _ _ => 1) (folded n) (flat n) moves

private theorem put_eq (h : ∀ j, j ≠ i → s j = t j) (x : Time) :
    put s i x = put t i x := by
  funext j
  by_cases e : j = i
  · simp [put,e]
  · simp [put,e,h j e]

private theorem clear_chain (a : clearTurn d s t i) (b : clearTurn d t v i) :
    clearTurn d s v i := by
  refine ⟨fun j h => (a.1 j h).trans (b.1 j h),fun x hx => ?_⟩
  have split : between (s i) (t i) x ∨ between (t i) (v i) x := by
    unfold between at *
    rcases hx with h|h <;> rcases le_total x.val (t i).val with p|p
    · exact .inl (.inl ⟨h.1,p⟩)
    · exact .inr (.inl ⟨p,h.2⟩)
    · exact .inr (.inr ⟨h.1,p⟩)
    · exact .inl (.inr ⟨p,h.2⟩)
  rcases split with u|u
  · exact a.2 x u
  · rw [put_eq a.1]
    exact b.2 x u

private theorem strict_clear (h : d.Subturn s t i) (safe : d.motion.Clear s) :
    clearTurn d s t i ∧ d.motion.Clear t := by
  have lo : put s i (s i) = s := by funext j; by_cases e : j = i <;> simp [put,e]
  have hi : put s i (t i) = t := by
    rw [put_eq h.1.2]
    funext j; by_cases e : j = i <;> simp [put,e]
  have ok : clearTurn d s t i := by
    refine ⟨h.1.2,fun x hx p q inner touch => ?_⟩
    have ord : OrderedAlong (s i) (t i) (s i) x := by
      rcases hx with a|a
      · exact .inl ⟨le_rfl,a⟩
      · exact .inr ⟨a.1,a.2,le_rfl⟩
    have low := h.2 _ _ ord _ _ touch
    rw [lo] at low
    exact safe p q inner low
  have ht := ok.2 (t i) (by
    rcases le_total (s i).val (t i).val with e|e
    · exact .inl ⟨e,le_rfl⟩
    · exact .inr ⟨le_rfl,e⟩)
  exact ⟨ok,hi ▸ ht⟩

private theorem recorded (h : d.Segments s t length) (safe : d.motion.Clear s) :
    ∃ j k, Moves d s t j length k := by
  induction h with
  | done => exact ⟨_,_,.done _⟩
  | move e _ ih =>
    obtain ⟨a,b⟩ := strict_clear e safe
    obtain ⟨_,_,r⟩ := ih b
    exact ⟨_,_,.step e.1.1 a r⟩

private theorem budget (p : Moves d s t next length stops) :
    finished t + stops ≤ finished s + length := by
  induction p with
  | done => simp
  | @step a b c i j l k change clear _ ih =>
    have e := ledger (show SingleChange a b i from ⟨change,clear.1⟩)
    have u : bit (b i) + interruption (b i) i j ≤ 1 := by
      by_cases h : b i = time.finish
      · simp [bit,interruption,h]
      · simp only [bit,ite_eq_right h,interruption]; split <;> omega
    omega

private def pending (d : Solid n) (x : Pose n) (s : Setting n) (next : Option (Fin n)) :=
  time.rest x = s ∨ ∃ i, next = some i ∧ clearTurn d (time.rest x) s i

private theorem to_binary {x : Pose n} (a : clearTurn d (time.rest x) t i)
    (ends : t i = time.start ∨ t i = time.finish) :
    time.rest x = t ∨
    (time.rest (toggle x i) = t ∧ d.motion.Weak x i) := by
  by_cases e : time.rest x i = t i
  · exact .inl (funext fun j => by by_cases h : j = i; exact h.symm ▸ e; exact a.1 j h)
  have h : time.rest (toggle x i) i = t i := by
    cases u : x i <;> rcases ends with v|v <;> simp [Clock.rest,toggle,u,v] at e ⊢
  refine .inr ⟨?_,?_⟩
  · funext j
    by_cases hj : j = i
    · subst j; exact h
    simpa [Clock.rest,toggle,hj] using a.1 j hj
  · intro r
    let w := if x i then time.rev r else r
    have eq : time.sweep x i r = put (time.rest x) i w := by rfl
    change d.motion.Clear (time.sweep x i r)
    rw [eq]
    apply a.2
    rw [←h]
    cases u : x i
    · simp only [Clock.rest,toggle,u,↓reduceIte,Bool.not_false]
      exact .inl w.property
    · simp only [Clock.rest,toggle,u,↓reduceIte,Bool.not_true]
      exact .inr w.property

private theorem coalesce (p : Moves d s t next length stops) (zero : stops = 0)
    (x y : Pose n) (start : pending d x s next) (last : t = time.rest y) :
    ∃ k, k ≤ length ∧ Count (Motion.Arc d.motion.Weak) (fun _ _ => 1) x y k := by
  induction p generalizing x with
  | done =>
    have h : time.rest x = time.rest y := by
      rcases start with e | ⟨i,e,_⟩
      · exact e.trans last
      · cases e
    have z : x = y := by
      funext i
      have e := congrFun h i
      cases a : x i <;> cases b : y i <;>
        simp [Clock.rest,a,b,start_ne_finish,start_ne_finish.symm] at e ⊢
    subst x
    exact ⟨0,le_rfl,.stay _⟩
  | @step a b c i j l k change clear _ ih =>
    have next0 : k = 0 := by omega
    have free : interruption (b i) i j = 0 := by omega
    have all : clearTurn d (time.rest x) b i := by
      rcases start with e|⟨u,e,h⟩
      · rw [e]; exact clear
      · cases e; exact clear_chain h clear
    have go (ready : pending d x b j) :
        ∃ u, u ≤ l+1 ∧ Count (Motion.Arc d.motion.Weak) (fun _ _ => 1) x y u := by
      obtain ⟨r,le,w⟩ := ih next0 x ready last
      exact ⟨r,by omega,w⟩
    by_cases e : j = some i
    · exact go (.inr ⟨i,e,all⟩)
    have ends : b i = time.start ∨ b i = time.finish := by
      unfold interruption at free
      split at free
      · tauto
      · contradiction
    rcases to_binary all ends with h|⟨h,w⟩
    · exact go (.inl h)
    obtain ⟨r,le,q⟩ := ih next0 (toggle x i) (.inl h) last
    exact ⟨1+r,by omega,.step ⟨i,rfl,w⟩ q⟩

def oneInterruptionIsOptimal (d : Solid n) :=
  sequential d (n+1) 1 ∧
  (∀ l k, sequential d l k → n+1 ≤ l ∧ (l = n+1 → k = 1)) ∧
  ∀ mode l, uninterrupted d mode l → n+2 ≤ l

private theorem optimal (b : Angular.Supplied n)
    (lower : ∀ mode l, uninterrupted b.drawing.solid mode l → n+2 ≤ l) :
    oneInterruptionIsOptimal b.drawing.solid := by
  have all (l k : Nat) (p : sequential b.drawing.solid l k) :
      n+1 ≤ l ∧ (l = n+1 → k = 1) := by
    obtain ⟨i,h⟩ := p
    have a := budget h
    have start : finished (time.rest (folded n)) = 0 := by
      simp [finished,bit,Clock.rest,folded,start_ne_finish]
    have done : finished (time.rest (flat n)) = n := by simp [finished,bit,Clock.rest,flat]
    have short (e : k = 0) : n+2 ≤ l := by
      obtain ⟨r,le,w⟩ := coalesce h e (folded _) (flat _) (.inl rfl) rfl
      exact (lower .weak r w).trans le
    rw [done,start] at a
    by_cases e : k = 0
    · have := short e
      omega
    · omega
  refine ⟨?_,all,lower⟩
  have p := b.valid.paused
  have e := (one_pause b.interior p).2
  obtain ⟨i,k,h⟩ := recorded p.segments b.drawing.solid.safe
  have eq := (all _ k ⟨i,h⟩).2 e
  exact ⟨i,e ▸ eq ▸ h⟩

private theorem long_of_meter (d : Solid n) (i : Fin n)
    (h : ∀ mode k, Count (Motion.Arc (legal d mode)) (Target.fee i)
        (folded n) (flat n) k → 3 ≤ k)
    (mode : Mode) (l : Nat) (p : uninterrupted d mode l) : n+2 ≤ l := by
  obtain ⟨k,r⟩ := Compact.Linear.attach i p
  have := Compact.Linear.required_turns i r
  have := h mode k r.counts.2
  omega

def faceCount (_ : Solid n) := Fintype.card (Fin (n+1))

def atLeastThreeTurns (d : Solid n) (i : Fin n) :=
  ∀ mode k, Count (Motion.Arc (legal d mode)) (Target.fee i)
    (folded n) (flat n) k → 3 ≤ k

theorem example_71 :
    ∃ b : Angular.Supplied 70,
      integerVertices b.drawing ∧ b.drawing.solid.Net ∧
      faceCount b.drawing.solid = 71 ∧ b.drawing.vertices.length = 138 ∧ b.sequence.length = 71 ∧
      b.drawing.solid.Paused b.index b.whenPaused
        (time.rest (folded 70)) (time.rest (flat 70)) 71 ∧
      oneInterruptionIsOptimal b.drawing.solid ∧
      (∀ mode, ¬Target.Wins b.drawing mode) ∧
      ∀ l k, sequential b.drawing.solid l k → 1 ≤ k := by
  obtain ⟨b,g,_,_,_,v,l,_,_,_,paused,no⟩ := Compact.Example.integer_71_no_pause_impossible
  have minimum := optimal b (by
    intro mode k w
    exact (no mode w.walk).elim)
  refine ⟨b,g,b.drawing.promise.2,by simp [faceCount],v,l,paused,minimum,no,?_⟩
  rintro u k ⟨_,p⟩
  by_contra h
  obtain ⟨r,_,a⟩ := coalesce p (by omega) (folded _) (flat _) (.inl rfl) rfl
  exact no .weak a.walk

open Plan.EmitPlane.Instrument Compact Compact.Emit
open Complexity Bridge.TapeSpace

theorem once_reduction (A : Language) (cert : InNP A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ d : Target.Drawing n,
      d.word = f w ∧ integerVertices d ∧ d.solid.Net ∧
      ∀ mode, A w ↔ ∃ order : List (Fin n), order.Perm (List.finRange n) ∧
        Once.Runs (PhysicalAngles.allowed d.solid mode) (folded n) order := by
  obtain ⟨f,p,reduce⟩ := Once.reduction A cert
  obtain ⟨g,q,scale⟩ := grid_machine
  refine ⟨_,q.comp p,fun w => ?_⟩
  obtain ⟨k,b,e,_,answer⟩ := reduce w
  refine ⟨_,grid b.drawing,(scale b.drawing).symm.trans (congrArg g e),
    grid_vertices b.drawing,(grid b.drawing).promise.2,fun mode => ?_⟩
  refine (answer mode).trans (Iff.trans ?_ (Once.physical (grid b.drawing) mode))
  unfold Once.Wins
  rw [grid_legal]

theorem common_reduction (A : Language) (space : InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ b : Angular.Supplied n,
      b.word = f w ∧ integerVertices b.drawing ∧ b.drawing.solid.Net ∧
      b.optimal ∧ b.sequence.length = n+1 ∧
      b.drawing.solid.Paused b.index b.whenPaused
        (time.rest (folded n)) (time.rest (flat n)) (n+1) ∧
      oneInterruptionIsOptimal b.drawing.solid ∧ atLeastThreeTurns b.drawing.solid b.index ∧
      ∀ mode, A w ↔ Target.Wins b.drawing mode := by
  obtain ⟨c,pos,lim,g⟩ := Forge.verified.apply
  obtain ⟨f,fast,build⟩ := Forge.six_program pos lim (g c pos le_rfl)
  obtain ⟨i,timeBound,reach⟩ := Latch.fixed_source A space
  obtain ⟨z,p,scale⟩ := supplied_machine
  refine ⟨_,p.comp (fast.comp timeBound),fun w => ?_⟩
  obtain ⟨a,e⟩ := build (i w)
  let v := fixed (i w)
  let b := integral a.supplied
  have turns : atLeastThreeTurns b.drawing.solid b.index := by
    intro mode k path
    unfold b at path
    erw [integral_legal a.supplied mode] at path
    have key := (Compact.physical v.G v.a v.b v.ha v.hb a.block a.forward mode k).mp path
    obtain ⟨⟨l,_,le⟩,odd⟩ := key
    omega
  have long := long_of_meter _ _ turns
  have q := b.valid.paused
  have len := (one_pause b.interior q).2
  refine ⟨_,b,(scale a.supplied).symm.trans (congrArg z e),integral_vertices a.supplied,
    b.drawing.promise.2,(integral_optimal _).mpr a.optimal,len,?_,optimal b long,turns,?_⟩
  · rw [len] at q
    exact q
  intro mode
  unfold b
  rw [Target.Wins,integral_legal]
  exact (reach w).trans (a.answer mode)

open Compact.Example

def familyMember (r q : Nat) (answer : Prop) (b : Angular.Supplied (q+16)) :=
  integerVertices b.drawing ∧ b.drawing.solid.Net ∧
  Nonempty (Plan.Shape (n:=q) b.drawing.solid) ∧
  faceCount b.drawing.solid = 38*r+33 ∧ b.drawing.vertices.length = 76*r+62 ∧
  b.sequence.length = 38*r+33 ∧ b.optimal ∧
  b.drawing.solid.Paused b.index b.whenPaused
    (time.rest (folded _)) (time.rest (flat _)) (38*r+33) ∧
  oneInterruptionIsOptimal b.drawing.solid ∧ atLeastThreeTurns b.drawing.solid b.index ∧
  (∀ mode, Target.Wins b.drawing mode ↔ answer) ∧
  ∀ mode l, uninterrupted b.drawing.solid mode l → 38*r+34 ≤ l

private theorem member {r : Nat} (x y : Logic.Word r) :
    ∃ b : Angular.Supplied (38*r+16+16), familyMember r (38*r+16) (x = y) b := by
  suffices h : ∃ b : Angular.Supplied (Logic.N (Example.register x y)+16),
      familyMember r (Logic.N (Example.register x y)) (x = y) b by
    rw [Example.data_size] at h
    exact h
  obtain ⟨b,g,o,shape,faces,verts,len,_,_,_,j,answer,meter⟩ := integer_family x y
  have long : ∀ mode l, uninterrupted b.drawing.solid mode l → hingeCount x y+2 ≤ l := by
    apply long_of_meter _ (index x y)
    intro mode k p
    exact ((meter mode k).mp p).2.1
  have paused := b.valid.paused
  rw [len] at paused
  have fc : faceCount b.drawing.solid = 38*r+33 := by
    rw [faceCount,Fintype.card_fin]
    exact faces
  have turns : atLeastThreeTurns b.drawing.solid b.index := by
    rw [j]
    exact fun mode k p => ((meter mode k).mp p).2.1
  refine ⟨b,g,b.drawing.promise.2,shape,fc,verts,len,o,paused,optimal b long,turns,answer,?_⟩
  intro mode l p
  have := long mode l p
  omega

def sameIncidencesAndCuts {q : Nat} (d e : Solid (q+16)) :=
  ∃ (s : Plan.Shape (n:=q) d) (t : Plan.Shape (n:=q) e),
    d.tree = e.tree ∧
    (∀ x ∈ Pattern.vertices q, ∀ f : Pattern.Face q,
      d.onFace (Pattern.number f) (s.atVertex x) ↔ e.onFace (Pattern.number f) (t.atVertex x)) ∧
    ∀ x ∈ Pattern.vertices q, ∀ y ∈ Pattern.vertices q,
      Plan.Cut d (s.atVertex x) (s.atVertex y) ↔ Plan.Cut e (t.atVertex x) (t.atVertex y)

theorem companion_family (r : Nat) (positive : 0 < r) :
    ∃ b c : Angular.Supplied (38*r+16+16),
      familyMember r (38*r+16) False b ∧ familyMember r (38*r+16) True c ∧
      sameIncidencesAndCuts (q:=38*r+16) b.drawing.solid c.drawing.solid := by
  let x : Logic.Word r := fun _ => false
  let y : Logic.Word r := fun _ => true
  have ne : x ≠ y := fun h => Bool.false_ne_true (congrFun h ⟨0,positive⟩)
  obtain ⟨b,hb⟩ := member x y
  obtain ⟨c,hc⟩ := member x x
  rw [eq_false ne] at hb
  rw [eq_true rfl] at hc
  obtain ⟨s⟩ := hb.2.2.1
  obtain ⟨t⟩ := hc.2.2.1
  refine ⟨b,c,hb,hc,s,t,s.fixed.trans t.fixed.symm,?_,?_⟩
  · intro a ha f
    exact (s.faces a ha f).trans (t.faces a ha f).symm
  intro a ha v hv
  exact (s.cut_iff ha hv).trans (t.cut_iff ha hv).symm

theorem companion_71 :
    ∃ b c : Angular.Supplied 70,
      sameIncidencesAndCuts (q:=54) b.drawing.solid c.drawing.solid ∧
      familyMember 1 54 False b ∧ familyMember 1 54 True c ∧
      (∀ mode, Target.Wins c.drawing mode) ∧
      ∀ mode l, uninterrupted c.drawing.solid mode l → 72 ≤ l := by
  obtain ⟨b,c,h,g,s⟩ := companion_family 1 (by decide)
  have keep := g
  obtain ⟨_,_,_,_,_,_,_,_,_,_,yes,lower⟩ := keep
  exact ⟨b,c,s,h,g,fun mode => (yes mode).mpr trivial,lower⟩

end
end Bloom.Results
