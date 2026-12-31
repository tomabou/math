import NR53.ShearForm

/-! The restored block diagonal form, the external form and the
change of basis. There are no physical contacts within a child. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n}
  {a t : ℕ}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable {k : H} {o : H → Prop} {d : H → Plate F n}
namespace Peel

section
variable (z : Peel R s p h P o)

theorem K_alt : Alt z.K := by
  apply Wedge.alt_of_entries
  · intro i; simp [K,(z.d (R.ofAxis i)).alt.diagonal]
  · intro i j
    by_cases e : R.ofAxis i = R.ofAxis j
    · simp only [K,of_apply,e,↓reduceIte]
      exact (z.d _).alt.entry _ _
    · simp [K,e,Ne.symm e]

theorem K_legal : Legal p s (matrixForm z.K_alt) := by
  intro i j m
  rw [matrix_at,K,of_apply] at m
  split at m
  next e =>
    have a := z.valid (R.ofAxis i)
    rw [a.price i rfl,a.price j e.symm]
    exact a.inside.legal i rfl j e.symm m
  · exact (m rfl).elim

def L := offsetMap (Wedge.home R) z.coeff
def L₀ := offsetMap (Wedge.home R) (supportAt p (Wedge.home R) z.coeff)

theorem shear : Shear p s (Wedge.home R) z.coeff z.L := by
  refine ⟨offset_axis _ _,?_,?_⟩
  · intro i
    rw [coeff,Wedge.home,R.own]
    exact (z.valid _).inside.pinned
  · intro i e
    have a := z.valid (R.ofAxis i)
    rw [Wedge.home,a.price _ (R.own _),a.price i rfl]
    exact a.inside.price i rfl e

def whole := (matrixForm z.K_alt).plus ((matrixForm D.form).pull z.L)
def mat : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => z.whole.val (axis F i) (axis F j)

theorem alt : Alt z.mat := Wedge.alt_of_entries (fun _ => z.whole.alt _)
    (fun _ _ => z.whole.skew _ _)

def split : SplitForm R.ofAxis (matrixForm z.alt) (matrixForm D.form) where
  localForm := matrixForm z.K_alt
  lift := z.L
  separate i j e := by simp [matrix_at,K,e]
  total i j := by rw [matrix_at z.alt];rfl

def ray (c : Fin n → F) := z.split.adj c

theorem ray_at (c : Fin n → F) (i : Fin n) :
    z.ray c i = c i + z.coeff i * c (Wedge.home R i) := by
  change c ⬝ᵥ z.L (axis F i) = _
  rw [z.shear.entry,dotProduct_add,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul]

theorem mat_at (i j : Fin n) :
    z.mat i j = z.K i j + (D.B i j + z.coeff j * D.B i (Wedge.home R j) +
      z.coeff i * (D.B (Wedge.home R i) j +
        z.coeff j * D.B (Wedge.home R i) (Wedge.home R j))) := by
  change (matrixForm z.K_alt).val (axis F i) (axis F j) +
    (matrixForm D.form).val (z.L (axis F i)) (z.L (axis F j)) = _
  simp only [z.shear.entry,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    matrix_at,smul_eq_mul]
  ring

theorem clean (old : NoInside R D.B) (i j) (a : z.pin i = z.pin j) :
    z.mat i j = 0 := by
  have e : R.ofAxis i = R.ofAxis j :=
    (z.parent i).symm.trans ((congrArg R.ofAxis a).trans (z.parent j))
  have m : z.K i j = 0 := by
    rw [K,of_apply,ite_eq_left e]
    rw [pin,pin,← e] at a
    exact (z.valid _).inside.distinct _ rfl _ e.symm a
  rw [z.mat_at,m]
  simp only [Wedge.home,old i j e,old i (R.hub _) (e.trans (R.own _).symm),
    old (R.hub _) j ((R.own _).trans e),old (R.hub _) (R.hub _)
      ((R.own _).trans (e.trans (R.own _).symm)),mul_zero,add_zero]

/-! Readout problem on the child slots and its exact grouping
back to the parent nodes. -/
def family : Family F (Fin n) z.Free where
  B := z.mat
  c := z.ray D.c
  J i := biv (axis F i.val) (axis F (z.pin i.val))
  form := z.alt
  dir _ := ⟨_,_,rfl⟩

def hubs : Hubs z.family z.Tops where
  ofAxis := z.name
  hub := Subtype.val
  tip := Subtype.val
  own := z.own
  diff i := Ne.symm i.property
  cover i := by
    by_cases a : z.pin i = i
    · exact Or.inl a.symm
    · exact Or.inr ⟨⟨i,a⟩,rfl⟩
  exists_tip := z.has_other
  direction _ := rfl

def parts (i : z.Tops) := z.part i.val
def boss (i : z.Tops) := R.ofAxis i.val

theorem belongs (i) : z.boss (z.hubs.ofAxis i) = R.ofAxis i := z.parent _

theorem loaded : Loaded z.hubs s p z.pile z.parts := z.lower

theorem parent_slot (k) :
    grouped z.parts z.boss k = Join (z.d k).parts (centers (z.d k).pin {i | R.ofAxis i = k}) := by
  have v : grouped z.parts z.boss k =
      Join (fun i => z.parts (z.name i)) (centers z.pin {i | R.ofAxis i = k}) :=
    by_center z.hubs z.parts _ (fun i => by simp only [Set.mem_ofPred_eq,z.belongs])
  rw [v]
  have e : centers z.pin {i | R.ofAxis i = k} =
      centers (z.d k).pin {i | R.ofAxis i = k} := by
    ext i
    simp only [centers,Set.mem_ofPred_eq,pin]
    exact and_congr_right (fun y => by rw [y])
  rw [e]
  apply Join.names (f := id) (g := id) _ (fun i q => ⟨q,rfl⟩)
  intro i a
  refine ⟨a,rfl,?_⟩
  have l : R.ofAxis i = k := a.1
  have m : z.pin i = i := by rw [pin,l]; exact a.2
  change (z.d (R.ofAxis (z.pin i))).parts (z.pin i) = (z.d k).parts i
  rw [m,l]

theorem backed (k : H) :
    Related (grouped z.parts z.boss k) (P k) z.split.send := by
  have a := (z.valid k).inside.raw
  rw [← z.parent_slot] at a
  intro w x
  rw [a]
  refine exists_congr fun u => and_congr_right fun q => ?_
  have y : OnAxes {i | R.ofAxis i = k} u := by
    obtain ⟨_,_,e⟩ := q
    exact Join.place e (fun l m _ _ _ _ v => ((z.lower l).place v).more (by
      intro i p
      rw [Set.mem_ofPred_eq,← z.belongs i,show z.hubs.ofAxis i = l from p]; exact m))
  have t : (z.d k).expose (R.hub k) u = z.split.send u := by
    change Wedge.push _ ((matrixForm (z.d k).alt).C u) =
      Wedge.push z.L ((matrixForm z.K_alt).C u)
    have g : (matrixForm (z.d k).alt).C u = (matrixForm z.K_alt).C u := by
      apply y.form_eq
      intro i e j m
      rw [matrix_at,matrix_at,K,of_apply,show R.ofAxis i = k from e,
        show R.ofAxis j = k from m,ite_eq_left rfl]
    rw [g]
    apply (y.contract _).image_eq
    intro i e
    rw [Plate.axis_at,z.shear.entry,coeff,Wedge.home,show R.ofAxis i = k from e]
  rw [t]

end

/-! Reading the post-pop contact matrix and source at zero slack.
Both are computed by the same formula as the physical table,
with only equal-price additions retained in the shear. -/
section
variable [Fintype U] {y : Drive F}
  (z : Peel R (paint n y) (evalAt n y.1.2) h P o) (v : OnRoot R y)

section

include v

omit [Fintype U] in
theorem aligned :
    Wedge.Compatible (evalAt n y.1.2) (paint n y) z.whole
      ((matrixForm (tight_alt (evalAt n y.1.2) (matrixForm z.K_alt))).plus
        ((matrixForm (trimmed D y.1.2).form).pull z.L₀)) :=
  z.K_legal.zero_slack.plus (v.priced.pull z.shear.priced)

omit [Fintype U] in
theorem feasible (i j) (e : z.mat i j ≠ 0) :
    0 ≤ y.1.2 i + y.1.2 j ∧ paint n y i + paint n y j = 0 :=
  ((z.aligned v) i).lower j e

def tight (v : OnRoot R y) : Opening (startHubs z.hubs y) (startHubs R y) where
  localForm := matrixForm (tight_alt (evalAt n y.1.2) (matrixForm z.K_alt))
  lift := z.L₀
  separate i j e := by
    change R.ofAxis i ≠ R.ofAxis j at e
    rw [matrix_at,tightMatrix,of_apply,matrix_at,K,of_apply,ite_eq_right e,ite_self]
  total i j := by
    have e := ((z.aligned v) i).tight j
    change _ = (matrixForm (trimmed z.family y.1.2).form).val _ _
    rw [matrix_at (trimmed z.family y.1.2).form,trim_at]
    exact e

omit [Fintype U] in
theorem exact_forms : SplitForm.Exact (S := startHubs R y) (R := startHubs z.hubs y)
    (evalAt n y.1.2) (paint n y) z.split (z.tight v) :=
  ⟨z.K_legal.zero_slack,z.shear.priced⟩

omit [Fintype U] in
theorem source :
    ∃ a : ℤ, ∀ i : Fin n,
      (z.ray D.c i ≠ 0 → 0 ≤ y.2.1 + y.1.2 i ∧ a + paint n y i = 0) ∧
      (z.tight v).adj (eqRow D y) i = eqRow z.family y i := by
  obtain ⟨b,m⟩ := v.data.mono
  let a : ℤ := -(if b then 1 else -1)
  have w : Priced (evalAt n y.1.2) (paint n y) y.2.1 a
      (dotProductEquiv F (Fin n) D.c) (dotProductEquiv F (Fin n) (eqRow D y)) := by
    constructor
    · intro i e
      rw [dotProductEquiv_apply_apply,dot_axis] at e
      refine ⟨v.base _ e,?_⟩
      simp [paint,m i e,a]
    · intro i
      rw [dotProductEquiv_apply_apply,dotProductEquiv_apply_apply,dot_axis,dot_axis];rfl
  exact ⟨a,fun i => z.shear.row w i⟩

omit [Fintype U] in
theorem input : (z.tight v).adj (eqRow D y) = eqRow z.family y := by
  obtain ⟨_,g⟩ := z.source v
  exact funext fun i => (g i).2

end

/-! The post-pop coordinate change fixes every axis and every
coordinate functional in an untouched part. -/
section

include v

omit v [Fintype U] in
theorem trivial (i) (e : ¬o (R.ofAxis i)) :
    z.coeff i = 0 ∧ z.pin i = Wedge.home R i ∧ ∀ j, z.K i j = 0 := by
  simp [coeff,pin,K,(z.valid _).stays e,still]

omit v [Fintype U] in
theorem identity (x : Fin n → F) (e : ∀ k, ¬o k) :
    z.ray x = x ∧ z.mat = D.B := by
  have a (i) := (z.trivial i (e _)).1
  have b (i j) := (z.trivial i (e _)).2.2 j
  constructor
  · ext i; simp [z.ray_at,a]
  · ext i j; simp [z.mat_at,a,b]

omit [Fintype U] in
theorem axis (i) (e : ¬o (R.ofAxis i)) :
    (z.tight v).lift (Skew.axis F i) = Skew.axis F i := by
  change z.L₀ (Skew.axis F i) = _
  unfold L₀
  rw [offset_axis]
  simp [supportAt,(z.trivial i e).1]

omit [Fintype U] in
theorem kept (i) (e : ¬o (R.ofAxis i)) (x : Fin n → F) :
    (z.tight v).lift x i = x i := by
  have b : (coord F i).comp (z.tight v).lift = coord F i := by
    apply (Pi.basisFun F (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    change (z.tight v).lift (Skew.axis F j) i = Skew.axis F j i
    by_cases h : R.ofAxis j = R.ofAxis i
    · rw [z.axis v j (by rwa [h])]
    change z.L₀ (Skew.axis F j) _ = _
    have q : i ≠ Wedge.home R j := by
      intro l
      apply h
      rw [l,Wedge.home,R.own]
    rw [L₀,offset_axis]
    simp [Skew.axis,q]
  exact DFunLike.congr_fun b x

variable {a₀ : Stages.Stage (Fin n)}

omit v [Fintype U] in
theorem revealed (z : Peel R (paint n y) (evalAt n y.1.2) h P o)
    (old : ∀ i, a₀.pin i = Wedge.home R i)
    (small : ∀ k, o k → a₀.level (R.hub k) = 1) :
    Reveals a₀ (startHubs R y) (startHubs z.hubs y) z.boss o :=
  ⟨old,z.belongs,fun i e => (z.trivial i e).2.1,small⟩

omit [Fintype U] in
theorem virtual (a : Reveals a₀ (startHubs R y) (startHubs z.hubs y) z.boss o)
    (e : ¬o k) :
    Opening.pieces (z.tight v) z.boss k = virtuals (startHubs R y) k := by
  refine a.virtual_kept e _ (fun i m => z.axis v i (show ¬o (R.ofAxis i) from
    by rw [show R.ofAxis i = k from m]; exact e)) ?_
  intro i j m _
  have l : ¬o (R.ofAxis i) := by rw [show R.ofAxis i = k from m]; exact e
  change (matrixForm (tight_alt _ (matrixForm z.K_alt))).val _ _ = 0
  rw [matrix_at,tightMatrix,of_apply,matrix_at,(z.trivial i l).2.2,ite_self]

end

end

end Peel

end NR53.Front
