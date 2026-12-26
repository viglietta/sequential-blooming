import OnceStops
import SequentialCounts
import OnceTotal
import BloomTotal
import Bloom.LeafProfile

namespace Bloom.Results
open Complexity Bridge.TapeSpace Spatial Spatial.Solid Dilate
open Search (Mode)
open ConvexUnfolding.SectionE.RegisteredPairMaps
noncomputable section

theorem theorem_one :
    ∃ b : Angular.Supplied 70,
      integerVertices b.drawing ∧ b.drawing.solid.Net ∧
      faceCount b.drawing.solid = 71 ∧ b.drawing.vertices.length = 138 ∧ b.sequence.length = 71 ∧
      b.drawing.solid.Paused b.index b.whenPaused
        (time.rest (folded 70)) (time.rest (flat 70)) 71 ∧
      oneInterruptionIsOptimal b.drawing.solid ∧
      (∀ mode, ¬Target.Wins b.drawing mode) ∧
      ∀ l k, sequential b.drawing.solid l k → 1 ≤ k :=
  example_71

theorem theorem_two (mode : Mode) :
    ∀ A : Language, InNP A →
      PolyRed A (integerOnceLanguage mode) ∧ PolyRed A (onceLanguage mode) :=
  fun A h => ⟨integer_once_hard mode A h,once_hard mode A h⟩

theorem theorem_three (mode : Mode) :
    Target.CompleteLanguage (Target.integerLanguage mode) ∧
    Target.CompleteLanguage (Target.language mode) :=
  ⟨Target.integerLanguage_complete mode,Target.language_complete mode⟩

theorem input_checks :
    InPSPACE Target.integerWord ∧ InPSPACE Target.validWord :=
  ⟨Target.integerWord_space,Target.validWord_space⟩

theorem reject_invalid (mode : Mode) (w : Word) :
    (¬Target.validWord w →
      ¬Target.language mode w ∧ ¬onceLanguage mode w) ∧
    (¬Target.integerWord w →
      ¬Target.integerLanguage mode w ∧ ¬integerOnceLanguage mode w) := by
  constructor
  · intro bad
    constructor
    · rintro ⟨n,d,e,_⟩
      exact bad ⟨n,d,e⟩
    rintro ⟨n,d,e,_⟩
    exact bad ⟨n,d,e⟩
  intro bad
  constructor
  · rintro ⟨n,d,i,e,_⟩
    exact bad ⟨n,d,i,e⟩
  rintro ⟨n,d,e,i,_⟩
  exact bad ⟨n,d,i,e⟩

theorem shortest_blooming_output (A : Language) (space : InPSPACE A) :
    ∃ f g : Word → Word, PolyTime f ∧ PolyTime g ∧
      ∀ w, ∃ n, ∃ b : Angular.Supplied n,
        b.drawing.word = f w ∧ Plan.label b.index b.stop b.sequence = g w ∧
        integerVertices b.drawing ∧ b.drawing.solid.Net ∧
        b.optimal ∧ b.sequence.length = n+1 ∧
        b.drawing.solid.Paused b.index b.whenPaused
          (time.rest (folded n)) (time.rest (flat n)) (n+1) ∧
        oneInterruptionIsOptimal b.drawing.solid ∧ atLeastThreeTurns b.drawing.solid b.index ∧
        ∀ mode, (A w ↔ Target.integerLanguage mode (f w)) ∧
          (A w ↔ Target.language mode (f w)) := by
  obtain ⟨u,t,r⟩ := common_reduction A space
  refine ⟨_,_,firstWord_polyTime.comp t,secondWord_polyTime.comp t,fun w => ?_⟩
  obtain ⟨n,b,e,i,net,o,len,pause,opt,turns,k⟩ := r w
  refine ⟨n,b,?_,?_,i,net,o,len,pause,opt,turns,fun mode => ?_⟩
  · rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair]
  · rw [Function.comp_apply,← e,Angular.Supplied.word,secondWord_pair]
  rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair,
    Target.integerLanguage_iff mode b.drawing i,Target.language_iff]
  exact ⟨k mode,k mode⟩

def simpleWithSevenHingeLeavesAndSixCutLeaves {n : Nat} (d : Solid (n+16)) : Prop :=
  (∀ p, d.vertex p → ∃ fs : List (Fin (n+17)), fs.Nodup ∧ fs.length = 3 ∧
    ∀ f, d.onFace f p ↔ f ∈ fs) ∧
  (∃ fs : List (Fin (n+17)), fs.Nodup ∧ fs.length = 7 ∧
    ∀ f, Pattern.Leaf d.tree f ↔ f ∈ fs) ∧
  (∃ vs : List V, vs.Nodup ∧ vs.length = 6 ∧
    ∀ p, (∃! q, Plan.Cut d p q) ↔ p ∈ vs) ∧
  Pattern.threeBranches d.tree ∧ d.tree = Pattern.tree n

open Pattern in
private theorem shape_bounds {n : Nat} {d : Solid (n+16)} (s : Plan.Shape (n:=n) d) :
    simpleWithSevenHingeLeavesAndSixCutLeaves d := by
  have image (fs : List (Face n)) (f : Fin (n+17)) :
      f ∈ fs.map number ↔ face f ∈ fs := by
    constructor
    · intro h
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp h
      simpa
    exact fun h => List.mem_map.mpr ⟨face f,h,number_face _⟩
  refine ⟨?_,?_,?_,s.fixed.symm ▸ three_branches n,s.fixed⟩
  · intro p hp
    obtain ⟨fs,u,v,h⟩ := s.simple p hp
    refine ⟨fs.map number,u.map number_injective,by simpa,fun f => ?_⟩
    rw [image,← h,number_face]
  · obtain ⟨nd,len,h⟩ := s.seven_leaves
    refine ⟨(leaves n).map number,nd.map number_injective,by simpa,fun f => ?_⟩
    rw [image,← h,number_face]
  obtain ⟨xs,nd,len,mem⟩ := CutLeaves.six n s.positive
  have cover (p : V) (hp : d.vertex p) : ∃ x ∈ vertices n, s.atVertex x = p :=
    List.mem_map.mp ((s.complete p).mpr hp)
  have listed (x) (hx : x ∈ xs) := ((mem x).mp hx).1
  refine ⟨xs.map s.atVertex,nd.map_on (fun x hx y hy => s.distinct x (listed x hx) y
    (listed y hy)),by simpa,?_⟩
  intro p
  constructor
  · rintro ⟨q,e,t⟩
    obtain ⟨x,hx,rfl⟩ := cover p e.1
    obtain ⟨y,hy,rfl⟩ := cover q e.2.1
    refine List.mem_map.mpr ⟨x,(mem x).mpr ⟨hx,y,(s.cut_iff hx hy).mp e,?_⟩,rfl⟩
    intro z hz
    exact s.distinct z hz.1.2.1 y hy (t _ ((s.cut_iff hx hz.1.2.1).mpr hz))
  intro h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,y,e,t⟩ := (mem x).mp hx
  refine ⟨s.atVertex y,(s.cut_iff a e.1.2.1).mpr e,?_⟩
  intro q eq
  obtain ⟨z,hz,rfl⟩ := cover q eq.2.1
  exact congrArg s.atVertex (t z ((s.cut_iff a hz).mp eq))

theorem once_hard_with_bounded_leaves (A : Language) (h : InNP A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ d : Target.Drawing (n+16),
      d.word = f w ∧ integerVertices d ∧ d.solid.Net ∧
      simpleWithSevenHingeLeavesAndSixCutLeaves d.solid ∧
      ∀ mode, (A w ↔ integerOnceLanguage mode (f w)) ∧ (A w ↔ onceLanguage mode (f w)) := by
  obtain ⟨f,p,k⟩ := Once.reduction A h
  obtain ⟨g,q,scale⟩ := grid_machine
  refine ⟨_,q.comp p,fun w => ?_⟩
  obtain ⟨n,b,e,s,a⟩ := k w
  obtain ⟨u⟩ := integral_shape b s
  let d := grid b.drawing
  have eq : d.word = (g ∘ f) w := (scale b.drawing).symm.trans (congrArg g e)
  have i := grid_vertices b.drawing
  refine ⟨n,d,eq,i,d.promise.2,shape_bounds u,fun mode => ?_⟩
  rw [← eq,integerOnceLanguage_iff,and_iff_right i,onceLanguage_iff]
  change (A w ↔ Once.Wins (grid b.drawing) mode) ∧ (A w ↔ Once.Wins (grid b.drawing) mode)
  unfold Once.Wins
  rw [grid_legal]
  exact ⟨a mode,a mode⟩

theorem uninterrupted_hard_with_bounded_leaves (A : Language) (h : InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ d : Target.Drawing (n+16),
      d.word = f w ∧ integerVertices d ∧ d.solid.Net ∧
      simpleWithSevenHingeLeavesAndSixCutLeaves d.solid ∧
      ∀ mode, (A w ↔ Target.integerLanguage mode (f w)) ∧ (A w ↔ Target.language mode (f w)) := by
  obtain ⟨f,p,k⟩ := integer_blooming_reduction A h
  refine ⟨_,firstWord_polyTime.comp p,fun w => ?_⟩
  obtain ⟨n,b,e,i,_,⟨s⟩,_,a⟩ := k w
  have eq : b.drawing.word = (firstWord ∘ f) w := by
    rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair]
  refine ⟨n,b.drawing,eq,i,b.drawing.promise.2,shape_bounds s,fun mode => ?_⟩
  rw [← eq,Target.integerLanguage_iff mode b.drawing i,Target.language_iff]
  exact ⟨a mode,a mode⟩

end
end Bloom.Results

namespace Bloom.Results
open Complexity Bridge.TapeSpace Spatial Spatial.Solid Dilate
open Search (Mode)
noncomputable section

theorem admission_exact {n : Nat} (b : Target.Drawing n) (m : Mode) :
    ((∃ l, sequentialUnder b.solid m l 0) ↔ ∃ l, uninterrupted b.solid m l) ∧
    ((∃ l, sequentialUnder b.solid m l 0) ↔ Target.Wins b m) ∧
    ((∃ l, sequentialUnder b.solid m l 0) ↔ Motion.Success (PhysicalAngles.allowed b.solid m)) ∧
    (∀ bound, (∃ l, l ≤ bound ∧ sequentialUnder b.solid m l 0) ↔
      ∃ l, l ≤ bound ∧ uninterrupted b.solid m l) ∧
    (sequentialUnder b.solid m n 0 ↔ Once.Physical b m) :=
  ⟨zero_iff_full b.solid m,zero_iff_wins b m,zero_iff_physical b m,
    zero_bounded_iff b.solid m,once_iff_physical b m⟩

def zeroLanguage (m : Mode) (w : Word) : Prop :=
  ∃ n, ∃ b : Target.Drawing n, b.word = w ∧ ∃ l, sequentialUnder b.solid m l 0

def integerZeroLanguage (m : Mode) (w : Word) : Prop :=
  ∃ n, ∃ b : Target.Drawing n, integerVertices b ∧ b.word = w ∧ ∃ l, sequentialUnder b.solid m l 0

def hingeLanguage (m : Mode) (w : Word) : Prop :=
  ∃ n, ∃ b : Target.Drawing n, b.word = w ∧ sequentialUnder b.solid m n 0

def integerHingeLanguage (m : Mode) (w : Word) : Prop :=
  ∃ n, ∃ b : Target.Drawing n, b.word = w ∧ integerVertices b ∧ sequentialUnder b.solid m n 0

theorem zero_language_exact (m : Mode) : zeroLanguage m = Target.language m := by
  funext w
  simp only [zeroLanguage,Target.language,zero_iff_wins]

theorem integer_zero_language_exact (m : Mode) : integerZeroLanguage m = Target.integerLanguage m := by
  funext w
  simp only [integerZeroLanguage,Target.integerLanguage,zero_iff_wins]

theorem hinge_language_exact (m : Mode) : hingeLanguage m = onceLanguage m := by
  funext w
  simp only [hingeLanguage,onceLanguage,once_iff_zero]

theorem integer_hinge_language_exact (m : Mode) : integerHingeLanguage m = integerOnceLanguage m := by
  funext w
  simp only [integerHingeLanguage,integerOnceLanguage,once_iff_zero]

theorem theorem_one_exact :
    ∃ b : Angular.Supplied 70, integerVertices b.drawing ∧ b.drawing.solid.Net ∧
      faceCount b.drawing.solid = 71 ∧ b.sequence.length = 71 ∧
      ∀ m, sequentialUnder b.drawing.solid m 71 1 ∧
        (∀ l k, sequentialUnder b.drawing.solid m l k → 1 ≤ k) ∧
        (∀ l k, shortestUnder b.drawing.solid m l k ↔ l = 71 ∧ k = 1) ∧
        ¬ Once.Wins b.drawing m := by
  obtain ⟨b,intg,net,faces,_,len,pause,opt,_,need⟩ := theorem_one
  refine ⟨b,intg,net,faces,len,fun m => ?_⟩
  have best := shortest_exact opt pause.segments m
  refine ⟨((best 71 1).mpr ⟨rfl,rfl⟩).1,fun l k h => need _ _ h.weak,best,?_⟩
  intro once
  have no := need 70 0 ((once_iff_zero b.drawing m).mp once).weak
  omega

theorem theorem_two_exact (m : Mode) :
    ∀ A : Language, InNP A →
      PolyRed A (integerHingeLanguage m) ∧ PolyRed A (hingeLanguage m) := by
  rw [integer_hinge_language_exact,hinge_language_exact]
  exact theorem_two m

theorem theorem_three_exact (m : Mode) :
    Target.CompleteLanguage (integerZeroLanguage m) ∧
    Target.CompleteLanguage (zeroLanguage m) := by
  rw [integer_zero_language_exact,zero_language_exact]
  exact theorem_three m

theorem reject_invalid_exact (m : Mode) (w : Word) :
    (¬Target.validWord w → ¬zeroLanguage m w ∧ ¬hingeLanguage m w) ∧
    (¬Target.integerWord w → ¬integerZeroLanguage m w ∧ ¬integerHingeLanguage m w) := by
  rw [integer_zero_language_exact,zero_language_exact,integer_hinge_language_exact,
    hinge_language_exact]
  exact reject_invalid m w

def extraMoves {n : Nat} (b : Angular.Supplied n) (m : Mode) :=
  ∃ l, b.sequence.length < l ∧ sequentialUnder b.drawing.solid m l 0

theorem extra_iff {n : Nat} (b : Angular.Supplied n) (m : Mode) (opt : suppliedShortest b m) :
    extraMoves b m ↔ Target.Wins b.drawing m := by
  rw [← zero_iff_wins]
  exact ⟨fun ⟨l,_,h⟩ => ⟨l,h⟩,fun ⟨l,h⟩ => ⟨l,supplied_gap opt h,h⟩⟩

theorem extra_moves_member (m : Mode) :
    ∃ L : Language, InPSPACE L ∧ ∀ {n}, ∀ b : Angular.Supplied n, suppliedShortest b m →
      (L b.word ↔ extraMoves b m) ∧
      (L b.word ↔ ∃ l, b.sequence.length < l ∧ uninterrupted b.drawing.solid m l) := by
  obtain ⟨L,p,q⟩ := (blooming_complete.1 m).1
  exact ⟨L,p,fun {_} b opt => ⟨(q b).trans (extra_iff b m opt).symm,
    (q b).trans (supplied_full_extra b m opt).symm⟩⟩

theorem extra_moves_hard (A : Language) (space : InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ b : Angular.Supplied n,
      b.word = f w ∧ integerVertices b.drawing ∧ b.drawing.solid.Net ∧ b.optimal ∧
      b.sequence.length = n+1 ∧ oneInterruptionIsOptimal b.drawing.solid ∧
      ∀ m, suppliedShortest b m ∧
        (∀ l k, shortestUnder b.drawing.solid m l k ↔ l = n+1 ∧ k = 1) ∧
        (∀ l, sequentialUnder b.drawing.solid m l 0 → n+2 ≤ l) ∧
        (A w ↔ extraMoves b m) ∧
        (A w ↔ ∃ l, b.sequence.length < l ∧ uninterrupted b.drawing.solid m l) := by
  obtain ⟨f,p,q⟩ := common_reduction A space
  refine ⟨f,p,fun w => ?_⟩
  obtain ⟨n,b,e,g,net,o,l,pause,opt,_,ans⟩ := q w
  refine ⟨n,b,e,g,net,o,l,opt,fun m => ?_⟩
  have shortest := shortest_supplied (b:=b) opt m
  exact ⟨shortest,shortest_exact opt pause.segments m,fun _ h => uninterrupted_lower opt h,
    (ans m).trans (extra_iff b m shortest).symm,
    (ans m).trans (supplied_full_extra b m shortest).symm⟩

theorem bounded_leaves_exact (A : Language) (space : InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ b : Target.Drawing (n+16),
      b.word = f w ∧ integerVertices b ∧ b.solid.Net ∧
      simpleWithSevenHingeLeavesAndSixCutLeaves b.solid ∧
      ∀ m, (A w ↔ integerZeroLanguage m (f w)) ∧ (A w ↔ zeroLanguage m (f w)) := by
  simp only [integer_zero_language_exact,zero_language_exact]
  exact uninterrupted_hard_with_bounded_leaves A space

theorem once_bounded_leaves_exact (A : Language) (cert : InNP A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ b : Target.Drawing (n+16),
      b.word = f w ∧ integerVertices b ∧ b.solid.Net ∧
      simpleWithSevenHingeLeavesAndSixCutLeaves b.solid ∧
      ∀ m, (A w ↔ integerHingeLanguage m (f w)) ∧ (A w ↔ hingeLanguage m (f w)) := by
  simp only [integer_hinge_language_exact,hinge_language_exact]
  exact once_hard_with_bounded_leaves A cert

def companionExact (r : Nat) (answer : Prop) (b : Angular.Supplied (38*r+16+16)) : Prop :=
  integerVertices b.drawing ∧ b.drawing.solid.Net ∧ faceCount b.drawing.solid = 38*r+33 ∧
  (∃ vs : List V, vs.Nodup ∧ vs.length = 76*r+62 ∧
    ∀ p, p ∈ vs ↔ b.drawing.solid.vertex p) ∧
  b.sequence.length = 38*r+33 ∧
  b.drawing.solid.Paused b.index b.whenPaused
    (time.rest (folded _)) (time.rest (flat _)) (38*r+33) ∧
  atLeastThreeTurns b.drawing.solid b.index ∧
  ∀ m, (∀ l k, shortestUnder b.drawing.solid m l k ↔ l = 38*r+33 ∧ k = 1) ∧
    ((∃ l, sequentialUnder b.drawing.solid m l 0) ↔ answer) ∧
    (∀ l, sequentialUnder b.drawing.solid m l 0 → 38*r+34 ≤ l)

private theorem exact_member {r : Nat} {answer : Prop} {b : Angular.Supplied (38*r+16+16)}
    (h : familyMember r (38*r+16) answer b) : companionExact r answer b := by
  obtain ⟨g,net,⟨s⟩,faces,_,len,_,pause,opt,turns,yes,_⟩ := h
  have count := s.cardinality
  refine ⟨g,net,faces,⟨s.points.map Target.real,count.2,?_,s.exactList⟩,len,pause,turns,
    fun m => ⟨shortest_exact opt pause.segments m,(zero_iff_wins b.drawing m).trans (yes m),
      fun _ path => uninterrupted_lower opt path⟩⟩
  rw [List.length_map,count.1]
  omega

theorem companion_family_exact (r : Nat) (positive : 0 < r) :
    ∃ b c : Angular.Supplied (38*r+16+16),
      companionExact r False b ∧ companionExact r True c ∧
      sameIncidencesAndCuts (q:=38*r+16) b.drawing.solid c.drawing.solid := by
  obtain ⟨b,c,hb,hc,same⟩ := companion_family r positive
  exact ⟨b,c,exact_member hb,exact_member hc,same⟩

theorem companion_71_exact :
    ∃ b c : Angular.Supplied 70,
      companionExact 1 False b ∧ companionExact 1 True c ∧
      sameIncidencesAndCuts (q:=54) b.drawing.solid c.drawing.solid :=
  companion_family_exact 1 (by decide)

end
end Bloom.Results
