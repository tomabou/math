import Rank2.Internal.NajiTurn
/-! Reflection of trivial homogeneous solutions by local complementation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {V A : Type} [AddCommGroup A] {E F : V → V → Prop}
  {f : V → V → A} {v i j k : V}

theorem Fixed.turn_pin (t : Fixed E v f 0) (p : Prime E) (hi : i ≠ v) :
    turn E f 0 v i v = 0 := by
  by_cases e : E v i
  · simp [turn,e,p.irref,p.symm e,outerVal]
  · have q := mt p.symm e
    simp [turn,e,q,p.irref,t.pin i hi]

theorem Fixed.turn_outer (p : Prime E) (hi : i ≠ v) (ei : ¬E v i) :
    turn E f 0 v v i = -f v i := by
  by_cases h : f v i = 0
  · simp [turn,ei,outerVal,hi,p.irref,h]
  · simp [turn,ei,outerVal,hi,p.irref,Ne.symm h]

def rewind (E : V → V → Prop) (v : V) (u : V → A) (i : V) :=
  if i = v then -u v else if E v i then u i - u v else 0

structure Reflected (E : V → V → Prop) (v : V) (f : V → V → A) (u : V → A) (c : A) : Prop where
  fields : Fixed E v f 0
  lin : ∀ i j, i ≠ j → ¬flip E v i j → turn E f 0 v i j = u i
  adj : ∀ i j, flip E v i j → turn E f 0 v i j = u i + u j + c

variable {u : V → A} {c : A}
theorem Reflected.pin (r : Reflected E v f u c) (p : Prime E) (e : E v i) :
    u i + u v + c = 0 :=
  (r.adj i v ((p.flip v).symm ((flip_pivot p v i).mpr e))).symm.trans
    (r.fields.turn_pin p (p.ne e).symm)

theorem Reflected.low (r : Reflected E v f u c) (p : Prime E) (hi : i ≠ v)
    (e : ¬E v i) : u i = 0 :=
  (r.lin i v hi (mt (p.flip v).symm (mt (flip_pivot p v i).mp e))).symm.trans
    (r.fields.turn_pin p hi)

theorem Reflected.row (r : Reflected E v f u c) (p : Prime E) (hi : i ≠ v)
    (e : ¬E v i) : f v i = -u v := by
  have q := r.lin v i hi.symm (mt (flip_pivot p v i).mp e)
  rw [Fixed.turn_outer p hi e] at q
  linear_combination (norm := abel) -q

theorem Reflected.val (r : Reflected E v f u c) (p : Prime E) (hi : i ≠ v)
    (e : ¬E v i) : outerVal f 0 v i = -u v := by
  simp [outerVal,hi,r.row p hi e]

theorem Reflected.nonedge (r : Reflected E v f u c) (p : Prime E)
    (hn : i ≠ j) (e : ¬E i j) : f i j = rewind E v u i := by
  by_cases hiv : i = v
  · subst i
    simpa [rewind] using r.row p hn.symm e
  by_cases hjv : j = v
  · subst j
    simp [rewind,hiv,mt p.symm e,r.fields.pin i hiv]
  by_cases hi : E v i <;> by_cases hj : E v j
  · have q := r.adj i j ((flip_on hi hj hn).mpr e)
    simp [turn,hi,hj] at q
    simp only [rewind,hiv,hi,ite_false,ite_true]
    linear_combination (norm := abel) q + r.pin p hj
  · have q := r.lin i j hn (mt (flip_far_right hj i).mp e)
    simp [turn,hi,hj,e,r.val p hjv hj] at q
    simp only [rewind,hiv,hi,ite_false,ite_true]
    linear_combination (norm := abel) q
  · simp [rewind,hiv,hi,r.fields.away p hj hi (mt p.symm e)]
  · have q := r.lin i j hn (mt (flip_far hi j).mp e)
    simpa [turn,hi,hj,e,r.val p hiv hi,r.val p hjv hj,r.low p hiv hi,rewind,hiv] using q

theorem Reflected.edge (r : Reflected E v f u c) (p : Prime E) (e : E i j) :
    f i j = rewind E v u i + rewind E v u j + (c+u v+u v+u v) := by
  by_cases hiv : i = v
  · subst i
    simp only [rewind,(p.ne e).symm,e,ite_false,ite_true,r.fields.inside p e]
    linear_combination (norm := abel) - r.pin p e
  by_cases hjv : j = v
  · subst j
    simp only [rewind,hiv,p.symm e,ite_false,ite_true,r.fields.pin i hiv]
    linear_combination (norm := abel) - r.pin p (p.symm e)
  by_cases hi : E v i <;> by_cases hj : E v j
  · have q := r.lin i j (p.ne e) (fun g => (flip_on hi hj (p.ne e)).mp g e)
    simp [turn,hi,hj] at q
    simp only [rewind,hiv,hjv,hi,hj,ite_false,ite_true]
    linear_combination (norm := abel) q - r.pin p hj
  · simp only [rewind,hiv,hjv,hi,hj,ite_false,ite_true,
      (r.fields.mixed p hi hj e).1,r.val p hjv hj]
    linear_combination (norm := abel) - r.pin p hi
  · simp only [rewind,hiv,hjv,hi,hj,ite_false,ite_true,
      (r.fields.mixed p hj hi (p.symm e)).2,r.val p hiv hi]
    linear_combination (norm := abel) - r.pin p hj
  · have q := r.adj i j ((flip_far hi j).mpr e)
    simp only [turn,hi,hj,e,r.val p hiv hi,r.low p hiv hi,r.low p hjv hj,ite_true,ite_false] at q
    simp only [rewind,hiv,hjv,hi,hj,ite_false]
    linear_combination (norm := abel) q

def Rigid (E : V → V → Prop) (A : Type) [AddCommGroup A] :=
  ∀ f : V → V → A, Eqns E f 0 → Trivial E f

theorem Rigid.back (p : Prime E) (r : Rigid (flip E v) A) : Rigid E A := by
  intro f h
  obtain ⟨u,t⟩ := h.fix p v
  obtain ⟨w,c,hl,ha⟩ := r _ (t.turn_valid p)
  have q := Reflected.mk t hl ha
  exact Trivial.restore u 0
    ⟨rewind E v w,c+w v+w v+w v,fun _ _ => q.nonedge p,fun _ _ => q.edge p⟩

theorem Via.rigid (r : Via E F) (p : Prime E) (h : Rigid F A) : Rigid E A := by
  induction r with
  | refl => exact h
  | step r v ih => exact ih (Rigid.back (r.prime p) h)

end Rank2.Internal.Naji
