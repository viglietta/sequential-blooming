import Blooming.DetourEdits

namespace Bloom.Signed.Detour.Estimate
open Logic
variable {m : Nat} {A : Type} {t : Test m A}
  {Adj : Word m → Word m → Prop} {s f x y : Word m}

def unit (t : Test m A) := 2*N t+1

theorem one_edge (g : Graph t Adj s f) {z : Bool} {w : Word m} {a : A → Bool}
    (ok : Ordinary t (put z x w a)) (edge : Adj x y) :
    ∃ c, Ordinary t (put (!z) y x c) ∧
      Edits t (put z x w a) (put (!z) y x c) (unit t) := by
  obtain ⟨c,u,v⟩ := prepared (z := z) g edge
  have same := within g.bounds ok u
  have toggle : Edit t (put z x y c) (put (!z) y x c) :=
    ⟨u,v,.inr (.inr (.inr (by cases z <;> exact ⟨by simp [put],rfl,rfl,rfl⟩)))⟩
  exact ⟨c,v,same.trans (Runs.unit toggle)⟩

theorem along_path (g : Graph t Adj s f) {z : Bool} {w : Word m} {a d : A → Bool}
    (ok : Ordinary t (put z x w a)) (dest : Ordinary t (put true f f d))
    {n : Nat} (p : Count Adj (fun _ _ => 1) x f n) :
    Edits t (put z x w a) (put true f f d) ((n+2)*unit t) := by
  induction p generalizing z w a with
  | stay =>
    cases z
    · obtain ⟨_,v,q⟩ := one_edge g ok g.finish
      exact (q.trans (within g.bounds v dest)).raise (by unfold unit;omega)
    · exact (within g.bounds ok dest).raise (by unfold unit;omega)
  | @step x y f n edge _ ih =>
    obtain ⟨c,v,q⟩ := one_edge g ok edge
    rw [show (1+n+2)*unit t = unit t+(n+2)*unit t by
      rw [show 1+n+2 = (n+2)+1 by omega,Nat.succ_mul,Nat.add_comm]]
    exact q.trans (ih g v dest)

theorem bounded (g : Graph t Adj s f) {n : Nat} (p : Count Adj (fun _ _ => 1) s f n) :
    ∃ b c, Entry t b ∧ Edits t b c ((n+2)*unit t) ∧ Exit t c := by
  obtain ⟨a,ea⟩ := g.witness g.source
  obtain ⟨d,ed⟩ := g.witness g.finish
  have start : Entry t (put false s s a) :=
    (entry_iff g.bounds _).mpr ⟨rfl,imb_encode _,imb_encode _,ea,by simp [put,encode,g.startBit]⟩
  have fin : Exit t (put true f f d) :=
    (exit_iff g.bounds _).mpr ⟨rfl,imb_encode _,imb_encode _,ed,by simp [put,encode,g.endBit]⟩
  exact ⟨_,_,start,along_path g (entry_ordinary start) (exit_ordinary fin) p,fin⟩

end Bloom.Signed.Detour.Estimate
