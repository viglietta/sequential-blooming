import Blooming.AngularSmallRoundQuick

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Compact.Emit Angular.Fan Angular.Fan.Round
noncomputable section

theorem half_fast {d : Fixed → Setup} {h : Fixed → ℚ} (c : ℚ)
    (u : Q encode (fun v => (d v).u)) (a : Q encode h) :
    Q encode (fun v => half (build c v (d v)) (h v)) := by
  obtain ⟨_,j,s,f⟩ := scales (y:=fun v : Fixed => raw c v (d v)) u (digits_time c)
  have y := f.mul (j.mul ((Q.const 983047752000).mul u))
  have z := f.mul (s.mul (((Q.const 2151293580).mul u).sub (Q.const 349116642)))
  have t := y.mul ((Q.const 1).sub z).inv
  exact (t.sub a).mul ((Q.const 1).add (t.mul a)).inv

def fill (d : Setup) (x : ℚ) : Setup := {d with cot := cot x,csc := csc x}

theorem fill_fast {d : Fixed → Setup} {h : Fixed → ℚ}
    (u : Q encode (fun v => (d v).u)) (x : Q encode h)
    (p : Q encode (fun v => (d v).pMix)) (r : Q encode (fun v => (d v).rMix))
    (probe : Vector encode (fun v => (d v).probe)) (axial : Q encode (fun v => (d v).axial))
    (t : ∀ i, Q encode (fun v => (d v).triangle i)) :
    Quick (fun v => fill (d v) (h v)) := by
  exact ⟨u,p,r,((Q.const 1).sub (x.mul x)).mul ((Q.const 2).mul x).inv,
    ((Q.const 1).add (x.mul x)).mul ((Q.const 2).mul x).inv,probe,axial,t⟩

theorem align_fast {d : Fixed → Setup} {h : Fixed → ℚ} (c : ℚ)
    (u : Q encode (fun v => (d v).u)) (a : Q encode h)
    (p : Q encode (fun v => (d v).pMix)) (r : Q encode (fun v => (d v).rMix))
    (probe : Vector encode (fun v => (d v).probe)) (axial : Q encode (fun v => (d v).axial))
    (t : ∀ i, Q encode (fun v => (d v).triangle i)) :
    Quick (fun v => align c v (d v) (h v)) := by
  exact fill_fast (d:=d) u (half_fast (d:=d) c u a) p r probe axial t

end
end Bloom.Plan.EmitPlane.Instrument
