import Blooming.OnceLogicRoute
import Blooming.CompactGraph

namespace Bloom.Once
open Logic Compact
open SingleCut.Marked (valid)
variable {m : Nat} (G : Compact.Net m) (a b : Word m) (i j : Fin m)

def aimed := retarget (test G a b) (pos i) (pos j)

def Both := ∃ x, valid G x ∧ x i = true ∧ x j = true

theorem hit_iff (ha : valid G a) (hb : valid G b) :
    Hit (aimed G a b i j) ↔ Both G i j := by
  have h : Bounds (aimed G a b i j) := bounds (graph G a b ha hb).bounds _ _
  constructor
  · rintro ⟨u,en,w⟩
    obtain ⟨_,_,_,e,f⟩ := (entry_iff h _).mp en
    obtain ⟨_,_,vx,vy,close⟩ := decode G a b u e
    change read u.X (pos i) = true at f
    change read u.Y (pos j) = true at w
    rcases close with same | ⟨k,_,other⟩
    · exact ⟨_,vx.1,f,(congrFun same (pos j)).trans w⟩
    by_cases hj : pos j = k
    · by_cases hi : pos i = k
      · exact ⟨_,vx.1,f,(congrArg (read u.X) (hj.trans hi.symm)).trans f⟩
      · exact ⟨_,vy.1,(other _ hi).symm.trans f,w⟩
    · exact ⟨_,vx.1,f,(other _ hj).trans w⟩
  · rintro ⟨x,v,l,r⟩
    have ok := (valid_plain G a b x).mpr v
    obtain ⟨z,hz⟩ := witness G a b (plain x) (plain x) ⟨ok,ok,.inl rfl⟩ false
    refine ⟨⟨encode (plain x),encode (plain x),z,false⟩,
      (entry_iff h _).mpr ⟨rfl,imb_encode _,imb_encode _,hz,?_⟩,?_⟩
    · change (x i == true) = true
      rw [l];rfl
    · change (x j == true) = true
      rw [r];rfl

variable {T M V : Type}
theorem equivalence (ha : valid G a) (hb : valid G b)
    {d : Motion (N (aimed G a b i j)+16) T M V}
    (fw : Route.Forward (aimed G a b i j) d.Strict)
    (block : Barriers (aimed G a b i j) d)
    (reads : block.view = Pattern.view (aimed G a b i j))
    (safe : d.Clear (d.clock.rest (folded _))) :
    (Motion.Success (only d.Strict) ↔ Both G i j) ∧
    (Motion.Success (only d.Weak) ↔ Both G i j) := by
  have e := iff_hit fw block reads (bounds (graph G a b ha hb).bounds _ _) safe
  exact ⟨e.1.trans (hit_iff G a b i j ha hb), e.2.trans (hit_iff G a b i j ha hb)⟩

end Bloom.Once
