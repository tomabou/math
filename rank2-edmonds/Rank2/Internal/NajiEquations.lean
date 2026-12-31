import Rank2.Internal.NajiFive

/-! Normalization for Naji equations with any constant of order dividing two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {V A : Type} [AddCommGroup A] {E : V → V → Prop}
  {e : A} {f g : V → V → A} {v i j k : V}

def basic (E : V → V → Prop) (u : V → A) (c : A) (i j : V) :=
  if E i j then u i + u j + c else u i

theorem Eqns.basic (p : Prime E) (u : V → A) (c : A) : Eqns E (Naji.basic E u c) 0 := by
  constructor
  · intro i j e
    simp [Naji.basic,e,p.symm e,add_comm (u i)]
  · intro i j k _ hi hk
    simp [Naji.basic,hi,hk]
  · intro i j k _ h ei ej
    have h' := mt p.symm h
    simp only [Naji.basic,p.symm ei,p.symm ej,h,h',ite_true,ite_false]
    abel

theorem Eqns.sub {e' : A} (s : Eqns E f e) (r : Eqns E g e') :
    Eqns E (fun i j => f i j - g i j) (e - e') := by
  constructor
  · intro i j h
    linear_combination (norm := abel) s.edge h - r.edge h
  · intro i j k e h j'
    rw [s.line e h j',r.line e h j']
  · intro i j k a h b c
    linear_combination (norm := abel) s.angle a h b c - r.angle a h b c

theorem Eqns.offset (s : Eqns E f e) (p : Prime E) (u : V → A) (c : A) :
    Eqns E (fun i j => f i j - Naji.basic E u c i j) e := by
  simpa only [sub_zero] using s.sub (Eqns.basic p u c)

theorem Eqns.restrict (s : Eqns E f e) (v : V) : Eqns (drop E v) (drop f v) e :=
  ⟨fun h => s.edge h, fun h a b => s.line h a b, fun h a b c =>
    s.angle (fun he => h (Subtype.ext he)) a b c⟩

theorem Trivial.restore (u : V → A) (c : A)
    (q : Trivial E (fun i j => f i j - basic E u c i j)) : Trivial E f := by
  obtain ⟨w,d,hk,he⟩ := q
  refine ⟨fun i => w i + u i,d+c,?_,?_⟩
  · intro i j hn h
    have := hk i j hn h
    simpa [basic,h,sub_eq_iff_eq_add] using this
  · intro i j e
    have := he i j e
    simp only [basic,e,ite_true] at this
    change f i j = (w i + u i) + (w j + u j) + (d + c)
    linear_combination (norm := abel) this

structure Fixed (E : V → V → Prop) (v : V) (f : V → V → A) (e : A) : Prop where
  valid : Eqns E f e
  pin : ∀ i, i ≠ v → f i v = 0

theorem Eqns.fix (s : Eqns E f e) (p : Prime E) (v : V) :
    ∃ u : V → A, Fixed E v (fun i j => f i j - Naji.basic E u 0 i j) e := by
  let u := fun i => if i = v then 0 else f i v
  refine ⟨u,s.offset p u 0,?_⟩
  intro i hi
  simp [Naji.basic,u,hi]

def outerVal (f : V → V → A) (e : A) (v i : V) :=
  if i = v then e else f v i

theorem Eqns.torsion (s : Eqns E f e) (p : Prime E) : e + e = 0 := by
  have := p.finite
  obtain ⟨v,-⟩ := (Set.ncard_pos (s := (Set.univ : Set V))).mp
    (by rw [Set.ncard_univ]; have := p.large; omega)
  obtain ⟨i,h⟩ := p.has v
  linear_combination (norm := abel) - s.edge h - s.edge (p.symm h)

theorem Fixed.inside (t : Fixed E v f e) (p : Prime E) (hi : E v i) :
    f v i = e := by
  simpa only [t.pin i (p.ne hi).symm,sub_zero] using t.valid.edge hi

theorem Fixed.pair (t : Fixed E v f e) (p : Prime E) (hi : E v i) (hj : E v j) (h : i ≠ j) :
    f i j - f j i = e := by
  by_cases a : E i j
  · exact t.valid.edge a
  have b := t.valid.angle h.symm (mt p.symm a) (p.symm hj) (p.symm hi)
  rw [t.inside p hi,t.inside p hj] at b
  simpa using b

theorem Fixed.outer (t : Fixed E v f e) (p : Prime E) (hi : ¬E v i) (hj : ¬E v j)
    (h : E i j) : outerVal f e v i = outerVal f e v j := by
  have hn : i ≠ v := fun he => hj (he ▸ h)
  have hm : j ≠ v := fun he => hi (he ▸ p.symm h)
  simp [outerVal,hn,hm,t.valid.line h hi hj]

theorem Fixed.mixed (t : Fixed E v f e) (p : Prime E) (hi : E v i) (hj : ¬E v j)
    (h : E i j) : f i j = -outerVal f e v j - e ∧ f j i = -outerVal f e v j := by
  have ht := t.valid.torsion p
  have a : f i j = -outerVal f e v j - e := by
    by_cases he : j = v
    · subst j
      simp only [outerVal,ite_true,t.pin i (p.ne hi).symm]
      linear_combination (norm := abel) ht
    have b := t.valid.angle (Ne.symm he) hj hi (p.symm h)
    rw [t.pin i (p.ne hi).symm,t.pin j he] at b
    simp only [outerVal,he,ite_false]
    linear_combination (norm := abel) -b
  exact ⟨a,by linear_combination (norm := abel) a - t.valid.edge h - ht⟩

theorem Fixed.away (t : Fixed E v f e) (p : Prime E) (hi : E v i) (hj : ¬E v j)
    (h : ¬E i j) : f j i = 0 := by
  have he : j ≠ v := fun he => h (he ▸ p.symm hi)
  exact (t.valid.line (p.symm hi) (mt p.symm h) (mt p.symm hj)).trans (t.pin j he)

def turn (E : V → V → Prop) (f : V → V → A) (e : A) (v i j : V) : A :=
  let g := outerVal f e v
  if E v i then
    if E v j then f i j + e
    else if E i j then g j - e else f i j - g j
  else if E v j then if E i j then g i else 0
  else if E i j then f i j + g i + g i + g i
  else if g i = g j then f i j else -f i j

theorem Fixed.turn_edge (t : Fixed E v f e) (p : Prime E) (h : flip E v i j) :
    turn E f e v i j - turn E f e v j i = e := by
  have hn := (p.flip v).ne h
  by_cases hi : E v i <;> by_cases hj : E v j
  · simp [turn,hi,hj,t.pair p hi hj hn]
  · have eij : E i j := by simpa [flip,hj] using h
    simp only [turn,hi,hj,eij,p.symm eij,ite_true,ite_false]
    linear_combination (norm := abel) - t.valid.torsion p
  · have eij := (flip_far hi j).mp h
    simp [turn,hi,hj,eij,p.symm eij]
  · have eij := (flip_far hi j).mp h
    simp only [turn,hi,hj,eij,p.symm eij,ite_true,ite_false]
    linear_combination (norm := abel) t.valid.edge eij + t.outer p hi hj eij +
      t.outer p hi hj eij + t.outer p hi hj eij

end Rank2.Internal.Naji
