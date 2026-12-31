import Rank2.Internal.NajiEquations
/-! Local complementation for the homogeneous and binary inhomogeneous systems. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {V A : Type} [AddCommGroup A] {E : V → V → Prop}
  {e : A} {f : V → V → A} {v i j k : V}

theorem line_distinct (p : Prime E) (h : E j k) (a : ¬E i j) (b : ¬E i k) :
    i ≠ j ∧ i ≠ k :=
  ⟨fun eq => b (eq ▸ h),fun eq => a (eq ▸ p.symm h)⟩

theorem flip_of_non (hi : E v i) (hj : E v j) (h : ¬flip E v i j) (hn : i ≠ j) :
    E i j := of_not_not (fun e => h ((flip_on hi hj hn).mpr e))

theorem flip_far_right (hj : ¬E v j) (i : V) : flip E v i j ↔ E i j := by
  simp [flip,hj]

theorem Fixed.line_mixed (t : Fixed E v f e) (p : Prime E) (h : flip E v j k)
    (a : ¬flip E v i j) (b : ¬flip E v i k) (hj : E v j) (hk : ¬E v k) :
    turn E f e v i j = turn E f e v i k := by
  have jk := (flip_far_right hk j).mp h
  have ik := mt (flip_far_right hk i).mpr b
  have nij := (line_distinct (p.flip v) h a b).1
  have nik := (line_distinct (p.flip v) h a b).2
  by_cases hi : E v i
  · have ij := flip_of_non hi hj a nij
    have s := t.valid.angle nik ik ij (p.symm jk)
    rw [(t.mixed p hj hk jk).1,t.away p hi hk ik] at s
    simp only [turn,hi,hj,hk,ik,ite_true,ite_false]
    linear_combination (norm := abel) s + t.pair p hi hj nij + t.valid.torsion p
  · have ij := mt (flip_far hi j).mpr a
    have q := t.away p hj hi (mt p.symm ij)
    have r := (t.valid.line jk ij ik).symm.trans q
    simp [turn,hi,hj,hk,ij,ik,r]

theorem Fixed.turn_line (t : Fixed E v f e) (p : Prime E) (h : flip E v j k)
    (a : ¬flip E v i j) (b : ¬flip E v i k) :
    turn E f e v i j = turn E f e v i k := by
  by_cases hj : E v j <;> by_cases hk : E v k
  · have hn := (p.flip v).ne h
    by_cases hi : E v i
    · obtain ⟨nij,nik⟩ := line_distinct (p.flip v) h a b
      have q := t.valid.angle hn ((flip_on hj hk hn).mp h)
        (p.symm (flip_of_non hi hj a nij)) (p.symm (flip_of_non hi hk b nik))
      simp only [turn,hi,hj,hk,ite_true]
      linear_combination (norm := abel) q - t.pair p hk hj hn.symm
    · have ij := mt (flip_far hi j).mpr a
      have ik := mt (flip_far hi k).mpr b
      simp [turn,hi,hj,hk,ij,ik]
  · exact t.line_mixed p h a b hj hk
  · exact (t.line_mixed p ((p.flip v).symm h) b a hk hj).symm
  · have jk := (flip_far hj k).mp h
    have ij := mt (flip_far_right hj i).mpr a
    have ik := mt (flip_far_right hk i).mpr b
    simp [turn,hj,hk,ij,ik,t.outer p hj hk jk,t.valid.line jk ij ik]

theorem Fixed.angle_mixed (t : Fixed E v f e) (p : Prime E) (hn : i ≠ j)
    (a : ¬flip E v i j) (b : flip E v i k) (c : flip E v j k) (hi : E v i) (hj : ¬E v j) :
    turn E f e v k i - turn E f e v k j + turn E f e v j i - turn E f e v i j = e := by
  have ij := mt (flip_far_right hj i).mpr a
  have ji := mt p.symm ij
  have jk := (flip_far hj k).mp c
  have kj := p.symm jk
  by_cases hk : E v k
  · have nik := (p.flip v).ne b
    have ik := (flip_on hi hk nik).mp b
    simp only [turn,hi,hj,hk,ij,ji,kj,ite_true,ite_false]
    linear_combination (norm := abel) t.pair p hk hi nik.symm - t.valid.line jk ij ik +
      t.valid.torsion p
  · have ik := (flip_far_right hk i).mp b
    have q := t.valid.angle hn ij ik jk
    rw [(t.mixed p hi hk ik).2,t.away p hi hj ij] at q
    simp only [turn,hi,hj,hk,ij,ji,kj,p.symm ik,ite_true,ite_false]
    linear_combination (norm := abel) q + t.outer p hj hk jk

theorem Fixed.turn_angle (t : Fixed E v f e) (p : Prime E) (hn : i ≠ j)
    (a : ¬flip E v i j) (b : flip E v i k) (c : flip E v j k) :
    turn E f e v k i - turn E f e v k j + turn E f e v j i - turn E f e v i j = e := by
  by_cases hi : E v i <;> by_cases hj : E v j
  · have ij := flip_of_non hi hj a hn
    by_cases hk : E v k
    · have ik := (flip_on hi hk ((p.flip v).ne b)).mp b
      have jk := (flip_on hj hk ((p.flip v).ne c)).mp c
      simp only [turn,hi,hj,hk,ite_true]
      linear_combination (norm := abel) t.pair p hj hi hn.symm +
        t.valid.line ij (mt p.symm ik) (mt p.symm jk)
    · have ik := (flip_far_right hk i).mp b
      have jk := (flip_far_right hk j).mp c
      simp only [turn,hi,hj,hk,p.symm ik,p.symm jk,ite_true,ite_false]
      linear_combination (norm := abel) t.pair p hj hi hn.symm
  · exact t.angle_mixed p hn a b c hi hj
  · have q := t.angle_mixed p hn.symm (mt (p.flip v).symm a) c b hj hi
    linear_combination (norm := abel) -q - t.valid.torsion p
  · have ij := mt (flip_far hi j).mpr a
    have ji := mt p.symm ij
    have ik := (flip_far hi k).mp b
    have jk := (flip_far hj k).mp c
    have q := t.valid.angle hn ij ik jk
    by_cases hk : E v k
    · rw [(t.mixed p hk hi (p.symm ik)).1,(t.mixed p hk hj (p.symm jk)).1] at q
      by_cases he : outerVal f e v i = outerVal f e v j
      · simp only [turn,hi,hj,hk,ij,ji,p.symm ik,p.symm jk,he,ite_true,ite_false]
        rw [he] at q
        linear_combination (norm := abel) q
      · simp only [turn,hi,hj,hk,ij,ji,p.symm ik,p.symm jk,he,Ne.symm he,ite_true,ite_false]
        linear_combination (norm := abel) -q - t.valid.torsion p
    · have u := (t.outer p hi hk ik).trans (t.outer p hj hk jk).symm
      simp only [turn,hi,hj,hk,ij,ji,p.symm ik,p.symm jk,u,ite_true,ite_false]
      linear_combination (norm := abel) q

theorem Fixed.turn_valid (t : Fixed E v f e) (p : Prime E) :
    Eqns (flip E v) (turn E f e v) e :=
  ⟨fun h => t.turn_edge p h,fun h a b => t.turn_line p h a b,
    fun hn a b c => t.turn_angle p hn a b c⟩

theorem Via.transport {F : V → V → Prop} (r : Via E F) (p : Prime E) (s : Eqns E f e) :
    ∃ g : V → V → A, Eqns F g e := by
  induction r with
  | refl => exact ⟨f,s⟩
  | step r v ih =>
    obtain ⟨g,q⟩ := ih
    obtain ⟨u,t⟩ := q.fix (r.prime p) v
    exact ⟨_,t.turn_valid (r.prime p)⟩

end Rank2.Internal.Naji
