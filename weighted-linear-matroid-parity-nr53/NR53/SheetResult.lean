import NR53.SheetData

/-! Restriction of the cut tree to base rows, auxiliary rows,
and the sites of the forced columns. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Matrix Finset Module Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}
variable {Z : Table F p h V} {v : Fin p × Bool → ℤ} {g : ↥J × Bool ≃ Fin r}
namespace Table

section

omit [Fintype V] [Field F] in
theorem side_mem (x : Fin (r+h+h)) (e : Fin h) :
    x ∈ (Z.dual g).side e ↔ Z.atRow g x ∈ Z.cuts.part e := by simp [dual]

omit [Fintype V] [Field F] in
theorem distance (x y : Fin (r+h+h)) :
    (Z.dual g).dist x y = Z.cuts.dist (Z.atRow g x) (Z.atRow g y) := by
  rw [Prices.edge,Cuts.dist]
  apply sum_congr rfl
  intro i _
  simp only [side_mem]
  rfl

variable (q : Z.Exact A J w v)
include q

end

/-! The selected real pairs contribute minus twice their
working cost. Each wire contributes its own length and
exactly one unmatched position to its own cut. -/
section

omit [Fintype V] [Field F] in
theorem sum_actual {Y : Type} [AddCommMonoid Y] (g : ↥J × Bool ≃ Fin r) (f : V → Y) :
    ∑ x, f (Z.atRow g x) =
      (∑ i : ↥J, (f (Z.names.first (i.val,true)) + f (Z.names.first (i.val,false)))) +
      (∑ e, (f (Z.names.extra e true) + f (Z.names.extra e false))) := by
  rw [← (arrange g h).sum_comp (fun x => f (Z.atRow g x)),Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,row_at,place]

variable (q : Z.Exact A J w v)
include q

end

/-! Contacts of ordinary and private columns. -/
section

omit [Fintype V] in
theorem real_col (i : Fin p) (b : Bool) :
    (Z.matrix g).col (Fin.castAdd h i,b) = Z.column g b (.inl i) := by
  change Z.column g b (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype V] in
theorem wire_col (e : Fin h) (b : Bool) :
    (Z.matrix g).col (Fin.natAdd p e,b) = Z.column g b (.inr e) := by
  change Z.column g b (finSumFinEquiv.symm (finSumFinEquiv (.inr e))) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype V] in
theorem basis_col (i : ↥J) (b : Bool) :
    (Z.matrix g).col (Fin.castAdd h i.val,b) =
      Pi.basisFun F (Fin (r+h+h)) (arrange g h (.inl (i,b))) := by
  rw [real_col,column,dite_eq_left i.property]

omit [Fintype V] in
theorem empty_col (i : Fin p) (u : i ∉ J) (b : Bool) :
    (Z.matrix g).col (Fin.castAdd h i,b) = Z.vector g (Z.names.first (i,b)) := by
  rw [real_col,column,dite_eq_right u]

omit [Fintype V] in
theorem last_col (e : Fin h) :
    (Z.matrix g).col (Fin.natAdd p e,true) =
      Pi.basisFun F (Fin (r+h+h)) (Fin.natAdd (r+h) e) := by
  rw [wire_col]; rfl

omit [Fintype V] in
theorem forced_col (e : Fin h) :
    (Z.matrix g).col (Fin.natAdd p e,false) =
      Z.vector g (Z.names.extra e true) := by rw [wire_col]; rfl

theorem unit_hit {R : ℕ} {x y : Fin R} (a : Pi.basisFun F (Fin R) y x ≠ 0) : x = y := by
  by_contra b
  simp [b] at a

omit [Fintype V] in
theorem vector_zero (y : V) (j : Fin h) :
    Z.vector g y (Fin.natAdd (r+h) j) = 0 := by
  simp [vector]

theorem at_front (g : ↥J × Bool ≃ Fin r) (i : ↥J × Bool) (h : ℕ) :
    (arrange g h (.inl i)).val < r+h :=
  (Fin.castAdd h (g i)).isLt

omit [Fintype V] in
theorem only_last (j : Fin h) (i : Fin (p+h)) (b : Bool)
    (a : Z.matrix g (Fin.natAdd (r+h) j) (i,b) ≠ 0) : i = Fin.natAdd p j ∧ b = true := by
  change (Z.matrix g).col (i,b) (Fin.natAdd (r+h) j) ≠ 0 at a
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i|i
  · change (Z.matrix g).col (Fin.castAdd h i,b) _ ≠ 0 at a
    by_cases y : i ∈ J
    · rw [basis_col (i := ⟨i,y⟩)] at a
      have e := unit_hit a
      have q := at_front g (⟨i,y⟩,b) h
      rw [← e] at q
      simp at q
    rw [empty_col i y,vector_zero] at a
    exact (a rfl).elim
  change (Z.matrix g).col (Fin.natAdd p i,b) _ ≠ 0 at a
  cases b
  · rw [forced_col,vector_zero] at a
    exact (a rfl).elim
  rw [last_col] at a
  have e : i = j := Fin.ext (by have := congrArg Fin.val (unit_hit a); simp at this; omega)
  exact ⟨congrArg (Fin.natAdd p) e,rfl⟩

omit [Fintype V] in
theorem neat (Z : Table F p h V) (g : ↥J × Bool ≃ Fin r) : Neat (Z.matrix g) :=
  ⟨⟨last_col,fun j i b y => (only_last j i b y).1⟩,
    fun j i => Classical.byContradiction fun y => Bool.false_ne_true (only_last j i false y).2⟩

end

/-! Scalar inequalities for the two legs of an ordinary pair. -/
section

omit [Fintype V] in
theorem vector_hit {y : V} {x : Fin (r+h+h)} (q : Z.vector g y x ≠ 0) :
    Z.mat (Z.atRow g x) y ≠ 0 := by
  unfold vector at q
  split at q
  · exact q
  exact (q rfl).elim

variable (q : Z.Exact A J w v)
include q

end

/-! Common units, free rows and free columns in one full-basis
test. No assumption is needed about the size of the candidate. -/
section

def interChange (J K : Selection p) (h : ℕ) : Pieces (J ∩ K) h ≃ Pieces (K ∩ J) h :=
  let f : ↥(J ∩ K : Selection p) ≃ ↥(K ∩ J : Selection p) :=
    { toFun i := ⟨i.val,mem_inter.mpr (mem_inter.mp i.property).symm⟩
      invFun i := ⟨i.val,mem_inter.mpr (mem_inter.mp i.property).symm⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  (f.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)

def rowOrder (g : ↥J × Bool ≃ Fin r) (K : Selection p) (h : ℕ) :=
  (slots J K h).trans (arrange g h)

def colOrder (J K : Selection p) (h : ℕ) :=
  ((Equiv.sumCongr (Equiv.refl _) (interChange J K h)).trans (slots K J h)).trans (labels K h)

def remRow (Z : Table F p h V) (J K : Selection p) : Pieces (J \ K) h → V
  | .inl (i,b) => Z.names.first (i.val,b)
  | .inr j => Z.names.extra j false

def remCol (Z : Table F p h V) (J K : Selection p) : Pieces (K \ J) h → V
  | .inl (i,b) => Z.names.first (i.val,b)
  | .inr j => Z.names.extra j true

def remap (Z : Table F p h V) (J K : Selection p) :=
  Sum.elim (Z.remRow J K) (Z.remCol J K)

omit [Fintype V] in
theorem sub_units (i : Pieces (J ∩ K) h) :
    (selected (Z.matrix g) (Extra.encode K univ)).col (colOrder J K h (.inr i)) =
      Pi.basisFun F (Fin (r+h+h)) (rowOrder g K h (.inr i)) := by
  rcases i with ⟨i,b⟩|j
  · exact basis_col (Z := Z) (g := g) ⟨i.val,(mem_inter.mp i.property).1⟩ b
  exact last_col (Z := Z) (g := g) j

omit [Field F] [Fintype V] in
theorem rem_row (x : Pieces (J \ K) h) :
    (rowOrder g K h (.inl x)).val < r+h ∧
    Z.atRow g (rowOrder g K h (.inl x)) = Z.remRow J K x := by
  rcases x with ⟨i,b⟩|j
  · exact ⟨at_front g (⟨i.val,(mem_sdiff.mp i.property).1⟩,b) h,
      row_at (Z := Z) (g := g) (.inl (⟨i.val,(mem_sdiff.mp i.property).1⟩,b))⟩
  exact ⟨(Fin.natAdd r j).isLt,row_at (Z := Z) (g := g) (.inr (j,false))⟩

omit [Fintype V] in
theorem rem_col (y : Pieces (K \ J) h) :
    (selected (Z.matrix g) (Extra.encode K univ)).col (colOrder J K h (.inl y)) =
      Z.vector g (Z.remCol J K y) := by
  rcases y with ⟨i,b⟩|j
  · exact empty_col (Z := Z) (g := g) i.val (mem_sdiff.mp i.property).2 b
  exact forced_col (Z := Z) (g := g) j

end

/-! The rows and columns of the residual minor give exactly
the toggled original axes together with every auxiliary axis. -/
section

omit [Field F] [Fintype V] in
theorem rem_inj (Z : Table F p h V) (J K : Selection p) :
    Function.Injective (Z.remap J K) := by
  rintro ((⟨i,b⟩|i)|(⟨i,b⟩|i)) ((⟨j,c⟩|j)|(⟨j,c⟩|j)) u <;>
    simp [remap,remRow,remCol,Names.first,Names.extra] at u ⊢ <;>
    try exact u
  · exact (mem_sdiff.mp i.property).2 (u.1.symm ▸ (mem_sdiff.mp j.property).1)
  · exact (mem_sdiff.mp i.property).2 (u.1.symm ▸ (mem_sdiff.mp j.property).1)

omit [Field F] [Fintype V] in
theorem rem_range (Z : Table F p h V) (J K : Selection p) :
    Set.range (Z.remap J K) = Z.names.keep (exchanged J K) := by
  ext x
  constructor
  · rintro ⟨((⟨i,b⟩|j)|(⟨i,b⟩|j)),rfl⟩
    · exact (Z.names.keep_first _ (i.val,b)).mpr (Or.inl i.property)
    · exact Z.names.keep_extra _ j false
    · exact (Z.names.keep_first _ (i.val,b)).mpr (Or.inr i.property)
    · exact Z.names.keep_extra _ j true
  obtain ⟨k,rfl⟩ := Z.names.surjective x
  rcases k with ⟨i,b⟩|⟨e,(_|_)⟩
  · intro h
    rcases (Z.names.keep_first _ (i,b)).mp h with v|v
    · exact ⟨.inl (.inl (⟨i,v⟩,b)),rfl⟩
    · exact ⟨.inr (.inl (⟨i,v⟩,b)),rfl⟩
  · exact fun _ => ⟨.inl (.inr e),rfl⟩
  exact fun _ => ⟨.inr (.inr e),rfl⟩

variable (q : Z.Exact A J w v)
include q

theorem Exact.row_sign (K : Selection p) (x : Pieces (J \ K) h) :
    Z.side (Z.remRow J K x) = 1 := by
  rcases x with ⟨i,b⟩|j
  · rw [remRow,q.fits.realSide,basisSide,ite_eq_left (mem_sdiff.mp i.property).1]
  exact q.row _

theorem Exact.col_sign (K : Selection p) (x : Pieces (K \ J) h) :
    Z.side (Z.remCol J K x) = -1 := by
  rcases x with ⟨i,b⟩|j
  · rw [remCol,q.fits.realSide,basisSide,ite_eq_right (mem_sdiff.mp i.property).2]
  rw [remCol,q.fits.across,q.row]

end

/-! Full readout at the end of a digit. Correctness means
equality of the entire family of complete bases. -/
section

def minor (Z : Table F p h V) (g : ↥J × Bool ≃ Fin r) (K : Selection p) :=
  (selected (Z.matrix g) (Extra.encode K univ)).submatrix
    (fun i => rowOrder g K h (.inl i)) (fun j => colOrder J K h (.inl j))

omit [Fintype V] in
theorem entry (x : Pieces (J \ K) h) (y : Pieces (K \ J) h) :
    Z.minor g K x y = Z.mat (Z.remRow J K x) (Z.remCol J K y) := by
  change (selected (Z.matrix g) (Extra.encode K univ)).col (colOrder J K h (.inl y))
    (rowOrder g K h (.inl x)) = _
  obtain ⟨e,f⟩ := rem_row (Z := Z) (g := g) x
  rw [rem_col,vector,ite_eq_left e,f]

variable (q : Z.Exact A J w v)
include q

theorem Exact.bi (g : ↥J × Bool ≃ Fin r) (K : Selection p) :
    biForm (Z.minor g K) = Z.mat.submatrix (Z.remap J K) (Z.remap J K) := by
  ext x y
  rcases x with x|x <;> rcases y with y|y
  · change 0 = Z.mat (Z.remRow J K x) (Z.remRow J K y)
    by_contra h
    have u := (q.fits.legal _ _ (Ne.symm h)).1
    rw [q.row_sign,q.row_sign] at u
    omega
  · exact entry _ _
  · change -Z.minor g K y x = Z.mat (Z.remCol J K x) (Z.remRow J K y)
    rw [entry,q.fits.alt.entry,neg_neg]
  · change 0 = Z.mat (Z.remCol J K x) (Z.remCol J K y)
    by_contra h
    have u := (q.fits.legal _ _ (Ne.symm h)).1
    rw [q.col_sign,q.col_sign] at u
    omega

theorem Exact.basis_iff (g : ↥J × Bool ≃ Fin r) (K : Selection p) :
    CompletePairs (Z.matrix g) (Extra.encode K univ) ↔ CompletePairs A K := by
  classical
  rw [cancel_units (rowOrder g K h) (colOrder J K h) sub_units]
  change Regular (biForm (Z.minor g K)) ↔ _
  rw [q.bi,range_regular,rem_range,and_iff_right (rem_inj _ _ _)]
  exact q.bases K

theorem Exact.extension (g : ↥J × Bool ≃ Fin r) : Extension A (Z.matrix g) := by
  intro K S
  constructor
  · intro y
    have b := (Z.neat g).toPrivate.all y
    exact ⟨(q.basis_iff g _).mp (b ▸ y),b⟩
  rintro ⟨y,rfl⟩
  exact (q.basis_iff g _).mpr y

end

end Table

end NR53.Phys
