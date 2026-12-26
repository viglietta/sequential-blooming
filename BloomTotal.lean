import BloomSyntax
import BloomGeometry
import EndSpace
import Blooming.IntegerBlooming

namespace Bloom.Target
open Complexity Bridge.TapeSpace Dilate Search.Binary.Gen Search.Binary.Turn
open Search (Mode)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def validWord (w : Word) := ∃ n, ∃ d : Drawing n, d.word = w

def integerWord (w : Word) := ∃ n, ∃ d : Drawing n, integerVertices d ∧ d.word = w

def language (m : Mode) (w : Word) :=
  ∃ n, ∃ d : Drawing n, d.word = w ∧ Wins d m

def integerLanguage (m : Mode) (w : Word) :=
  ∃ n, ∃ d : Drawing n, integerVertices d ∧ d.word = w ∧ Wins d m

def CompleteLanguage (L : Language) :=
  InPSPACE L ∧ ∀ A : Language, InPSPACE A →
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, A w ↔ L (f w)

private theorem asLanguage {P : Language} (h : Can id P) : InPSPACE P := by
  obtain ⟨L,s,t⟩ := h
  have eq : L = P := funext fun w => propext (t w)
  rwa [← eq]

private theorem den_one (a : ℚ) : a.den = 1 ↔ ∃ z : ℤ, a = z := by
  constructor
  · intro h
    have e := Rat.mkRat_self a
    rw [Rat.mkRat_eq_div,h] at e
    exact ⟨a.num,by simpa using e.symm⟩
  · rintro ⟨z,rfl⟩
    simp

private theorem coordinate (q : PointQ) :
    (q.1.den = 1 ∧ q.2.1.den = 1 ∧ q.2.2.den = 1) ↔ lattice q := by
  simp only [den_one,lattice]
  constructor
  · rintro ⟨⟨i,u⟩,⟨j,v⟩,⟨k,t⟩⟩
    exact ⟨i,j,k,Prod.ext u (Prod.ext v t)⟩
  · rintro ⟨i,j,k,rfl⟩
    exact ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩

def Record.geometric (x : Record) := Checking.Admissible x.packet x.vertices

def Record.flat (x : Record) := Search.RealSpace.FlatNet.accepts x.packet .strict = true

def Record.integral (x : Record) := ∀ q ∈ x.vertices, lattice q

theorem Record.integral_space : Can Record.word Record.integral := by
  refine (Checking.integer_vertices Record.packet Record.vertices (Fast.self Record.word)).change ?_
  intro x
  exact forall_congr' fun q => forall_congr' fun _ => coordinate q

theorem Record.geometric_space : Can Record.word Record.geometric :=
  Checking.admissible Record.packet Record.vertices (Fast.self Record.word)

theorem Record.flat_space : Can Record.word Record.flat := by
  obtain ⟨L,s,ok⟩ := Search.RealSpace.FlatNet.space .strict
  exact ⟨L,s,fun x => ok x.n x.packet x.vertices⟩

theorem Drawing.geometric {n : Nat} (d : Drawing n) : d.record.geometric :=
  ⟨d.solid,d.correct,d.promise.1,d.exactList⟩

theorem Drawing.flat {n : Nat} (d : Drawing n) : d.record.flat :=
  (Search.RealSpace.FlatNet.strict d.correct).mpr d.promise.2

theorem Record.realize (x : Record) (g : x.geometric) (f : x.flat) :
    ∃ d : Drawing x.n, d.record = x := by
  obtain ⟨D,r,a,v⟩ := g
  exact ⟨⟨D,x.packet,x.vertices,v,r,a,(Search.RealSpace.FlatNet.strict r).mp f⟩,rfl⟩

theorem validWord_space : InPSPACE validWord := by
  apply asLanguage
  refine (Record.check (Record.geometric_space.and Record.flat_space)).change ?_
  intro w
  constructor
  · rintro ⟨x,e,g,f⟩
    obtain ⟨d,h⟩ := x.realize g f
    exact ⟨_,d,(congrArg Record.word h).trans e⟩
  · rintro ⟨_,d,e⟩
    exact ⟨d.record,e,d.geometric,d.flat⟩

theorem integerWord_space : InPSPACE integerWord := by
  apply asLanguage
  refine (Record.check (Record.geometric_space.and
    (Record.flat_space.and Record.integral_space))).change ?_
  intro w
  constructor
  · rintro ⟨x,e,g,f,i⟩
    obtain ⟨d,h⟩ := x.realize g f
    have t : d.record.integral := h.symm ▸ i
    exact ⟨_,d,t,(congrArg Record.word h).trans e⟩
  · rintro ⟨_,d,i,e⟩
    exact ⟨d.record,e,d.geometric,d.flat,i⟩

theorem integerWord_iff {n : Nat} (d : Drawing n) :
    integerWord d.word ↔ integerVertices d := by
  constructor
  · rintro ⟨_,c,i,e⟩
    have eq : c.record = d.record := Record.word_injective e
    exact (show d.record.integral from eq ▸ (show c.record.integral from i))
  exact fun h => ⟨_,d,h,rfl⟩

theorem language_iff (m : Mode) {n : Nat} (d : Drawing n) :
    language m d.word ↔ Wins d m := by
  obtain ⟨L,_,ok⟩ := (complete_turns m).1
  constructor
  · rintro ⟨_,c,e,h⟩
    exact (ok d).mp (e ▸ (ok c).mpr h)
  exact fun h => ⟨_,d,rfl,h⟩

theorem integerLanguage_iff (m : Mode) {n : Nat} (d : Drawing n) (h : integerVertices d) :
    integerLanguage m d.word ↔ Wins d m := by
  constructor
  · rintro ⟨_,c,_,e,s⟩
    exact (language_iff m d).mp ⟨_,c,e,s⟩
  exact fun s => ⟨_,d,h,rfl,s⟩

theorem language_space (m : Mode) : InPSPACE (language m) := by
  obtain ⟨L,s,ok⟩ := (complete_turns m).1
  have v : Can id validWord := ⟨_,validWord_space,fun _ => Iff.rfl⟩
  have p : Can id L := ⟨_,s,fun _ => Iff.rfl⟩
  apply asLanguage
  refine (v.and p).change ?_
  intro w
  constructor
  · rintro ⟨⟨_,d,rfl⟩,h⟩
    exact ⟨_,d,rfl,(ok d).mp h⟩
  · rintro ⟨_,d,rfl,h⟩
    exact ⟨⟨_,d,rfl⟩,(ok d).mpr h⟩

theorem integerLanguage_exact (m : Mode) (w : Word) :
    integerLanguage m w ↔ integerWord w ∧ language m w := by
  constructor
  · rintro ⟨_,d,i,e,s⟩
    exact ⟨⟨_,d,i,e⟩,_,d,e,s⟩
  · rintro ⟨⟨_,d,i,rfl⟩,h⟩
    exact ⟨_,d,i,rfl,(language_iff m d).mp h⟩

theorem integerLanguage_space (m : Mode) : InPSPACE (integerLanguage m) := by
  have v : Can id integerWord := ⟨_,integerWord_space,fun _ => Iff.rfl⟩
  have u : Can id (language m) := ⟨_,language_space m,fun _ => Iff.rfl⟩
  exact asLanguage ((v.and u).change fun w => (integerLanguage_exact m w).symm)

theorem language_complete (m : Mode) : CompleteLanguage (language m) := by
  refine ⟨language_space m,?_⟩
  intro A h
  obtain ⟨f,t,r⟩ := (complete_turns m).2 A h
  refine ⟨f,t,fun w => ?_⟩
  obtain ⟨_,d,e,a⟩ := r w
  rw [← e,language_iff]
  exact a

theorem integerLanguage_complete (m : Mode) : CompleteLanguage (integerLanguage m) := by
  refine ⟨integerLanguage_space m,?_⟩
  intro A h
  obtain ⟨f,t,r⟩ := (integer_blooming_complete m).2.2 A h
  refine ⟨f,t,fun w => ?_⟩
  obtain ⟨_,d,e,i,a⟩ := r w
  rw [← e,integerLanguage_iff m d i]
  exact a

end Bloom.Target
