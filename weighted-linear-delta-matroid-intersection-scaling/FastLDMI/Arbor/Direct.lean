import FastLDMI.Arbor.Chart

/-! # Direct sums of the physical readout matrices -/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Polar
open Bundle Arbor
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype I] [DecidableEq I]
  {g : V → I} {L M A B : Matrix V V K}

def piece (g : V → I) (L : Matrix V V K) (i : I) : Matrix (Part g i) (Part g i) K :=
  L.submatrix Subtype.val Subtype.val

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem slice_block (g : V → I) (L : Matrix V V K) (i j : V) :
    blocks g (piece g L) i j = if g i = g j then L i j else 0 := by
  rw [blocks_row g _ (g i) (⟨i,rfl⟩ : Part g (g i))]
  by_cases e : g i = g j
  · rw [if_pos e]
    exact congrFun (atV_lone ..) (⟨j,e.symm⟩ : Part g (g i))
  rw [if_neg e]
  exact congrFun (atV_lone_ne g (Ne.symm e) _) (⟨j,rfl⟩ : Part g (g j))

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem LocalTo.border (l : LocalTo g L) (i : I) : Borderless (fun j => g j = i) L :=
  fun {_ _} e => by simp only [l e]

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem LocalTo.blocks_eq (l : LocalTo g L) : blocks g (piece g L) = L := by
  ext i j
  rw [slice_block]; split
  · rfl
  exact (l.zero (by assumption)).symm

theorem LocalTo.unit (l : LocalTo g L) (u : ∀ i, IsUnit (piece g L i).det) :
    IsUnit L.det := by
  rw [← l.blocks_eq,unit_iff]
  intro v e
  refine eqV g fun i => ?_
  have h := congrArg (atV g i) e
  rw [blocks_mv,atV_zero] at h
  exact unit_iff.mp (u _) _ h

omit [Fintype I] in
theorem LocalTo.piece_unit (l : LocalTo g L) (u : IsUnit L.det) (i : I) :
    IsUnit (piece g L i).det := (l.border i).unit (Span.subtype _) u

omit [Fintype I] in
theorem LocalTo.piece_inv (l : LocalTo g L) (u : IsUnit L.det) (i : I) :
    (piece g L i)⁻¹ = piece g L⁻¹ i := (l.border i).sub_inv (Span.subtype _) u

omit [Fintype I] in
theorem LocalTo.piece_basis (l : LocalTo g L) (u : IsUnit L.det) (i : I)
    (B : Matrix V V K) :
    piece g (Table.inBasis L B) i = Table.inBasis (piece g L i) (piece g B i) :=
  (l.border i).sub_basis (Span.subtype _) u B

omit [Fintype I] in
theorem LocalTo.weave_basis (l : LocalTo g L) (u : IsUnit L.det) :
    weave g (fun i => basis (piece g L i)) = basis L := by
  ext x y
  induction x using allH g with
  | h i x =>
    induction y using allH g with
    | h j y =>
      by_cases d : j = i
      · subst j
        rw [weave_at]
        rcases x with x|x <;> rcases y with y|y
        · rfl
        · rfl
        · rfl
        change (piece g L i)⁻¹ y x = _
        rw [l.piece_inv u]; rfl
      rw [weave_off g _ d]
      rcases x with x|x <;> rcases y with y|y
      · exact (l.zero (i := x.val) (j := y.val) (by rw [x.property,y.property]; exact Ne.symm d)).symm
      · rfl
      · rfl
      exact (l.inv.zero (i := y.val) (j := x.val) (by rw [x.property,y.property]; exact d)).symm

/-- Contact on different children, stored in current coordinates. -/
def exterior (g : V → I) (L A : Matrix V V K) :=
  Matrix.of fun i j => if g i = g j then 0 else Table.inBasis L (-A) i j

theorem LocalTo.screen_join (l : LocalTo g L) (u : IsUnit L.det) (A : Matrix V V K) :
    slide (exterior g L A) * weave g (fun i => screen (piece g L i) (piece g A i)) =
      screen L A := by
  let C := Table.inBasis L (-A)
  have v (i) : screen (piece g L i) (piece g A i) =
      slide (piece g C i) * basis (piece g L i) := by
    rw [screen,basis_slide (l.piece_unit u _),show C = _ from rfl,l.piece_basis u]; rfl
  have t : exterior g L A + blocks g (piece g C) = C := by
    ext i j
    rw [add_apply,slice_block,exterior,of_apply]
    split <;> simp [C]
  simp only [v]
  rw [← weave_mul,weave_slide,l.weave_basis u,← Matrix.mul_assoc,slide_mul,t,
    screen,basis_slide u]; rfl

end
end FastLDMI.Polar
