import Blooming.DilateBase
import Blooming.ScaleWordRead
import Bridge.EmitRat

namespace Bloom.Dilate
open Search.Binary.Gen Complexity ConvexUnfolding Bridge.Emit Bridge.GateInit
open SectionE.RegisteredPairMaps
open SectionE.SignedRationalNormalization (encode)
open SectionI.Reg (rangeW_polyTime rangeW_spec mapWith_polyTime mapWith_spec rep ratWord natBits_value)
open SectionI.Reg3 (prodW prodW_polyTime prodW_value prodL prodL_pos dvd_prodL encodeList_append)
open SectionF.RegisteredListFold (encodeList)
noncomputable section

def lattice (p : Target.PointQ) : Prop :=
  ∃ x y z : ℤ, p = ((x : ℚ), (y : ℚ), (z : ℚ))

def integerVertices {n : ℕ} (d : Target.Drawing n) : Prop :=
  ∀ p ∈ d.vertices, lattice p

private def coords (p : Target.PointQ) := [p.1,p.2.1,p.2.2]
private def denominator (v : List Target.PointQ) := prodL ((v.flatMap coords).map Rat.den)
def factor (v : List Target.PointQ) : ℚ := (denominator v : ℚ)

theorem factor_pos (v : List Target.PointQ) : 0 < factor v := by
  apply Rat.natCast_pos.mpr
  apply prodL_pos
  intro n hn
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hn
  exact q.den_pos

theorem factor_grid (v : List Target.PointQ) :
    ∀ p ∈ v.map (point (factor v)), lattice p := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have integer (a : ℚ) (ha : a ∈ coords q) : ∃ i : ℤ, factor v * a = (i : ℚ) := by
    have dv : a.den ∣ denominator v :=
      dvd_prodL _ _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨q,hq,ha⟩))
    obtain ⟨k,hk⟩ := dv
    have cancel : a * (a.den:Rat) = (a.num:Rat) := by
      have e := Rat.mkRat_self a
      rw [Rat.mkRat_eq_div] at e
      exact (congrArg (fun x : Rat => x * (a.den:Rat)) e.symm).trans
        (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr a.den_pos)))
    refine ⟨a.num * (k : ℤ),?_⟩
    rw [Rat.mul_comm,factor,hk,Rat.natCast_mul,← Rat.mul_assoc,cancel,
      Rat.intCast_mul,Rat.intCast_natCast]
  obtain ⟨x,e⟩ := integer q.1 (by simp [coords])
  obtain ⟨y,g⟩ := integer q.2.1 (by simp [coords])
  obtain ⟨z,k⟩ := integer q.2.2 (by simp [coords])
  exact ⟨x,y,z,Prod.ext e (Prod.ext g k)⟩

private def pointWord (p : Target.PointQ) :=
  pairWords (ratWord p.1) (pairWords (ratWord p.2.1) (ratWord p.2.2))
private def points (v : List Target.PointQ) := encodeList (v.map pointWord)

private def fields (z : Word) : Word :=
  let p := secondWord z
  pairWords (firstWord p) (pairWords (firstWord (secondWord p))
    (pairWords (secondWord (secondWord p)) []))

private def flatten := concat fields (fun _ => []) (fun w => w)
private def den (w : Word) := secondWord (secondWord w)
private def denominators := across (fun w => den (secondWord w)) (fun _ => []) (fun w => w)
private def multiplier (w : Word) := Bridge.Emit.Q.cast (prodW (denominators (flatten w)))

private theorem multiplier_poly : PolyTime multiplier := by
  have p := secondWord_polyTime
  have tail := polyTime_comp secondWord_polyTime p
  have h : PolyTime fields := pair_poly (polyTime_comp firstWord_polyTime p)
    (pair_poly (polyTime_comp firstWord_polyTime tail)
      (pair_poly (polyTime_comp secondWord_polyTime tail) (const_poly [])))
  have f : PolyTime flatten := concat_poly h (const_poly []) polyTime_id
  have t : PolyTime denominators := across_poly (polyTime_comp (g:=den) tail p)
    (const_poly []) polyTime_id
  exact polyTime_comp (g:=Bridge.Emit.Q.cast) Bridge.Emit.Q.cast_poly
    (polyTime_comp (g:=prodW) prodW_polyTime (polyTime_comp (g:=denominators) t f))

private theorem multiplier_spec (v : List Target.PointQ) :
    multiplier (points v) = ratWord (factor v) := by
  have flat : flatten (points v) = encodeList ((v.flatMap coords).map ratWord) := by
    rw [flatten,concat_spec _ _ _ _ (v.map pointWord) rfl,List.flatMap_map]
    induction v with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,List.flatMap_cons,ih,List.map_append,encodeList_append]
      simp only [fields,pointWord,firstWord_pair,secondWord_pair]
      rfl
  rw [multiplier,flat,Bridge.Emit.Q.cast_spec]
  congr 2
  simp only [denominators,across,mapWith_spec,prodW_value,List.map_map,
    Function.comp_def,secondWord_pair,den,ratWord,encode,natBits_value,denominator]

private theorem table {X : Type} {w : X → Word} {n : X → Nat}
    {d : ∀ x, Target.Drawing (n x)} (h : Fast w fun x => (d x).word) :
    Fast w (fun x => points (d x).vertices) := by
  let size := fun x => (d x).vertices.length
  have len : Len w size := vertex_count (d:=d) h
  have v := vertex_q (d:=fun i : Mark size => d i.1) (h.lift size) (fun i => i.2) (idx w size)
  obtain ⟨r,rp,hr⟩ := v.1.pair (v.2.1.pair v.2.2)
  have ps := ((Fast.self w).pair (len.call rangeW_polyTime)).call (mapWith_polyTime _ rp)
  refine ps.change fun x => ?_
  have e : (fun j : Fin (size x) => r (pairWords (w x) (rep j.val))) =
      fun j => pointWord ((d x).vertices.get j) :=
    funext (fun j => hr ⟨x,j⟩)
  rw [rangeW_spec,mapWith_spec,← enum_eq]
  simp only [List.map_map,Function.comp_def]
  rw [e]
  have key := congrArg points (List.map_get_finRange (d x).vertices)
  simpa only [points,List.map_map,Function.comp_def] using key

theorem factor_time {X : Type} {w : X → Word} {n : X → Nat}
    {d : ∀ x, Target.Drawing (n x)} (h : Fast w fun x => (d x).word) :
    Plan.EmitPlane.Q w (fun x => factor (d x).vertices) :=
  ((table (d:=d) h).call multiplier_poly).change fun _ => multiplier_spec _

end
end Bloom.Dilate
