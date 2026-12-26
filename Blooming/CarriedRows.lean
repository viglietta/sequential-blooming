import Blooming.FlatRows

namespace Bloom.Plan.IntegerHull
open Pattern Target Spatial Branch
variable {n : Nat}

namespace Data
variable (d : Data n) (q w : Fin (n+16))

def baseA := d.plane (face q.succ)
def baseB := d.plane (face ((Pattern.tree n).parent q))
def baseU := cp (d.baseA q) (d.baseB q)
def baseL (f : Face n) := cp (d.plane f) (d.baseU q)
def baseK (f : Face n) :=
  mix (2*lhs (d.baseA q) (d.baseB q)) (d.baseL q f) (cp (d.baseL q f) (d.baseU q))
def pivot := d.vertex (Raw.endpoint q)

def carry := d.liftedRow w true (d.baseL q (face w.succ)) (d.pivot q) 0 &&
    d.liftedRow w true (d.baseK q (face w.succ)) (d.pivot q) 0

def band (p : Quad) := d.liftedRow w true (d.baseU q) p 0 &&
    (faces n).all fun f =>
      if q ∈ (Pattern.tree n).path (number f) then d.lowerRow f (d.baseU q) p else true

variable {d q w}

theorem normalA (ok : d.check = true) : 0 < Spatial.sq (v (d.baseA q)) :=
  (d.signs ok).normal_pos _
theorem normalB (ok : d.check = true) : 0 < Spatial.sq (v (d.baseB q)) :=
  (d.signs ok).normal_pos _

theorem baseAcute (h : d.firstCheck q = true) : 0 < Spatial.dot (v (d.baseA q)) (v (d.baseB q)) := by
  rw [inner]
  rw [firstCheck,Bool.and_eq_true] at h
  have p : 0 < lhs (d.baseA q) (d.baseB q) := of_decide_eq_true h.1
  exact_mod_cast p

theorem band_pass (ok : d.check = true) {p : Quad} (pp : 0 < p.w) (h : d.band q w p = true)
    {j} (m : q ∈ (Pattern.tree n).path j) {x} (hx : (d.signs ok).body.onFace j x) :
    0 ≤ Spatial.dot (v (d.baseU q)) ((d.signs ok).body.before w j x - atQ p) := by
  rw [band,Bool.and_eq_true,List.all_eq_true] at h
  unfold Solid.before
  split
  next eq => exact (row_positive ok pp h.1 (eq ▸ hx)).le
  next =>
    have g := h.2 (face j) ((face_count n).2.2 _)
    rw [number_face,ite_eq_left m] at g
    apply lower_pass ok pp g
    rwa [number_face]

theorem carried (ok : d.check = true) (test : d.firstCheck q = true) (h : d.carry q w = true)
    {j} (m : q ∈ (Pattern.tree n).path j) (e : j ≠ q.succ)
    {x} (hx : (d.signs ok).body.onFace j x) :
    let z := (d.signs ok).body.before w j x - atQ (d.pivot q)
    0 < Spatial.dot (v (d.baseL q (face j))) z ∧ 0 < Spatial.dot (v (d.baseK q (face j))) z := by
  have pp := pos ok (Raw.endpoint_spec (d.signs ok).positive q).1
  dsimp only
  unfold Solid.before
  split
  next eq =>
    subst j
    rw [carry,Bool.and_eq_true] at h
    exact ⟨row_positive ok pp h.1 hx,row_positive ok pp h.2 hx⟩
  next =>
    have proper : Raw.Signs.Proper q (face j) := by
      rw [Raw.Signs.Proper,number_face];exact ⟨m,e⟩
    rw [firstCheck,Bool.and_eq_true] at test
    have g := List.all_eq_true.mp test.2 (face j) ((face_count n).2.2 _)
    rw [ite_eq_left proper,List.all_eq_true] at g
    have fg : (d.signs ok).body.onFace (number (face j)) x := by rwa [number_face]
    constructor
    · apply (d.signs ok).above _ _ fg
      intro y hy mem
      have t := g _ hy
      rw [ite_eq_left mem,Bool.and_eq_true] at t
      exact ahead_pos (pos ok hy) pp t.1
    apply (d.signs ok).above _ _ fg
    intro y hy mem
    have t := g _ hy
    rw [ite_eq_left mem,Bool.and_eq_true] at t
    exact ahead_pos (pos ok hy) pp t.2

end Data
end Bloom.Plan.IntegerHull
