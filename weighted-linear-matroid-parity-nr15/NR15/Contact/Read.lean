import NR15.Contact.Append

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}

namespace Labels

variable (b : Labels A s Z π) (p : Flip.Correct x A s X)
include b p

theorem suitable (i : Fin n) (j : Fin (n+Aux.width π)) (h : carrier (Aux.width π) Z i j ≠ 0) :
    s i = colorsAt (x,π) n j := by
  revert h
  refine Fin.addCases ?_ ?_ j
  · intro k h
    rw [old_color p]
    by_cases e : i = k
    · exact congrArg _ e
    · exact False.elim (h (by simp [carrier,e]))
  · intro k h
    rw [new_color p]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact b.color _ k.isLt i (by simpa only [carrier,of_apply,extra] using h)

theorem row (i j : Fin (n+Aux.width π)) (gi : colorsAt (x,π) n i = true) :
    read (x,π) i.val j.val = table A (carrier (Aux.width π) Z) i j := by
  revert gi
  refine Fin.addCases ?_ ?_ i
  · intro a g
    rw [old_color p] at g
    refine Fin.addCases ?_ ?_ j
    · intro k
      rw [oo]
      simp [read,p.src.size,a.isLt,k.isLt,p.src.row a k g]
    · intro k
      rw [ox]
      simpa [read,p.src.size,a.isLt] using b.right a g _ k.isLt
  · intro a g
    rw [new_color p,decide_eq_true_eq] at g
    refine Fin.addCases ?_ ?_ j
    · intro k
      rw [xo]
      simpa [read,p.src.size,k.isLt] using b.left _ g k
    · intro k
      rw [xx]
      simpa [read,p.src.size] using b.square _ g _ k.isLt

theorem encode :
    Flip.Encodes (amend (x,π)).1 (table A (carrier (Aux.width π) Z)) (colorsAt (x,π) n) := by
  have sz : total (x,π) = n+Aux.width π := by simp only [total,p.src.size]
  refine ⟨sz,fun _ => rfl,?_,alt p.src.alt _,graded p.src.graded (b.suitable p)⟩
  intro i j g
  exact (selected_at (show i.val < total (x,π) by rw [sz];exact i.isLt)
    (show j.val < total (x,π) by rw [sz];exact j.isLt) _ (d:=colors (x,π)) g).trans
    (b.row p _ _ g)
end Labels

theorem mask (p : Flip.Correct x A s X) (π : Aux.Table F) (i : Fin (n+Aux.width π)) :
    (amend (x,π)).2 i.val = true ↔ i ∈ X.map (Fin.castAdd (Aux.width π)) := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    have a : Function.Injective (Fin.castAdd (Aux.width π) : Fin n → _) :=
      fun a b e => Fin.ext (congrArg (fun l : Fin (n+Aux.width π) => l.val) e)
    simp [amend,p.src.size,k.isLt,p.mask,a.eq_iff]
  · intro k
    have z : ∀ j : Fin n, Fin.castAdd (Aux.width π) j ≠ Fin.natAdd n k := by
      intro j e
      have g := congrArg Fin.val e
      simp only [Fin.val_castAdd,Fin.val_natAdd] at g
      omega
    simp [amend,p.src.size,tab,z]


end NR15.Contact
