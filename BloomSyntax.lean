import BloomClimb
import Blooming.BitMachineBoolean

namespace Bloom.Target
open Search.Binary Search.Binary.Gen Search.Binary.Turn
open scoped Classical

theorem syntax_time : Bit id (fun w : Word => decide (∃ x : Record, x.word = w)) := by
  have q := Syntax.reencode.eq (Fast.self id)
  have t := Syntax.report_time.eq (Fast.const [])
  apply (q.branch t (Bit.const false)).change
  intro w
  simp only [← Syntax.canonical,decide_eq_true_eq]
  split <;> simp_all [Syntax.report_ok]

theorem syntax_check : Can id (fun w => ∃ x : Record, x.word = w) :=
  (Can.bit syntax_time).change fun _ => decide_eq_true_iff

theorem Record.check {p : Record → Prop} (test : Can Record.word p) :
    Can id (fun w => ∃ x : Record, x.word = w ∧ p x) := by
  obtain ⟨L,space,ok⟩ := test
  have c : Can id L := ⟨L,space,fun _ => Iff.rfl⟩
  apply (syntax_check.and c).change
  intro w
  constructor
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,rfl,(ok x).mp h⟩
  · rintro ⟨x,rfl,h⟩
    exact ⟨⟨x,rfl⟩,(ok x).mpr h⟩

theorem Record.check_time {p : Record → Prop}
    (test : Bit Record.word (fun x => decide (p x))) :
    Bit id (fun w : Word => decide (∃ x : Record, x.word = w ∧ p x)) := by
  obtain ⟨f,t,ok⟩ := test
  apply (syntax_time.branch ((Fast.self id).call t) (Bit.const false)).change
  intro w
  simp only [decide_eq_true_eq]
  split
  · rename_i yes
    obtain ⟨x,rfl⟩ := yes
    rw [id_eq,ok]
    have e : (∃ y : Record, y.word = x.word ∧ p y) ↔ p x := by
      simp only [Record.word_injective.eq_iff,exists_eq_left]
    simp [e]
  · rename_i no
    have e : ¬∃ x : Record, x.word = w ∧ p x :=
      fun ⟨x,h,_⟩ => no ⟨x,h⟩
    simp [e]

end Bloom.Target
