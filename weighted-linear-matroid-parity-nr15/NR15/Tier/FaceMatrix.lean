import NR15.Tier.Faces

/-! Representation by the black-to-white chart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Sum Finset Matrix NR15.Tier.Ordinary
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {Z : Chart.Form F (pairs x)}

def square (x : Hand F) (Z : Chart.Form F (pairs x)) :=
  Z.submatrix (face x ∘ inl) (face x ∘ inr)

theorem Positive.bip (p : Positive x Z) :
    (bipartite (square x Z)).submatrix (face x).symm (face x).symm = Z := by
  ext i j
  obtain ⟨i,rfl⟩ := (face x).surjective i
  obtain ⟨j,rfl⟩ := (face x).surjective j
  rw [submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have s := p.standard.choose_spec
  rcases i with i|i <;> rcases j with j|j
  · exact (s.same _ _ (iff_of_true (left_selected x i) (left_selected x j))).symm
  · rfl
  · exact (s.alt.entry _ _).symm
  · exact (s.same _ _ (iff_of_false (right_unselected x i) (right_unselected x j))).symm

theorem Positive.odd_eq (p : Positive x Z) (V : Selection (pairs x)) :
    Builder.originalCheck (x:=scene x) (square x Z) (probeAt x) (face x).symm V =
    check x Z (column x) V := by
  have d : probeAt x ∘ (face x).symm = column x := by ext i;simp [probeAt]
  change padded (border ((bipartite (square x Z)).submatrix (face x).symm (face x).symm)
    (probeAt x ∘ (face x).symm)) _ = _
  rw [d,p.bip]
  rfl

def Aligned (x : Hand F) (Z : Chart.Form F (pairs x)) : Prop :=
  ∃ e, Ledger.Standard (chart x) (selected x) Z e ∧ Roll.Lines e (number x)

theorem aligned {n : ℕ} {X : Front.Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
    {f : Axis x ↪ Fin n} {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F}
    (a : Site x X ρ j f) (b : Wire.Reader.Computed X ρ C u Y W) :
    Aligned x (Y.submatrix f f) := by
  obtain ⟨e,l⟩ := (order x).lines
  exact ⟨e,a.standard b e l,l⟩

theorem Aligned.cell (p : Aligned x Z) (i : Dark x) (j : Pale x) :
    grid x i.val (address x (inr j)) = square x Z i j := by
  obtain ⟨e,h,b⟩ := p
  have n := right_unselected x j
  obtain ⟨u,rfl⟩ := e.surjective i
  have r : face x (inl (e u)) = Ledger.leg _ u := by
    apply (number x).injective
    exact Fin.ext ((address_left _ _).trans (b _ _))
  change (chart x) _ (face x (inr j)) = Z (face x (inl (e u))) (face x (inr j))
  rw [r,h.entry u _ n]

theorem Aligned.represents (p : Aligned x Z) :
    Builder.Represents (scene x) (square x Z) (probeAt x) (face x).symm
      (Builder.locY (scene x)) := by
  have d (i : Axis x) (k : Side x) (h : (face x).symm i = k) :
      Builder.locY (scene x) i = address x k :=
    (loc_number x i).trans ((address_back x i).symm.trans (congrArg (address x) h))
  refine ⟨rfl,Builder.locY_lt (scene x),Builder.locY_inj (scene x),?_,?_,?_,?_,?_⟩
  · exact fun i => congrArg (needle x) (address_left x i).symm
  · exact fun y i h => (tab_in 0 id (Builder.locY_lt (scene x) y)).trans ((d y _ h).trans (address_left x i))
  · intro y j h
    exact (Nat.le_add_right (rows x) j.val).trans_eq ((address_right x j).symm.trans ((tab_in 0 id (Builder.locY_lt (scene x) y)).trans (d y _ h)).symm)
  · intro y j h i
    exact (congrArg (grid x i.val) (d y _ h)).trans (p.cell i j)
  · exact fun y j h => congrArg (needle x) (d y _ h)

end NR15.Tier.Deal
