import NR15.Lith.Press
import NR15.Labels.Result
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith



open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}


open NR15.Labels NR15.Height
variable {f d : Ext F (Fin n → F) →ₗ[F] F}

theorem inspect (e : Built b α π q s P B) (al : Aligned a α)
    (g : Exchange A L c a J K T M N) (post : NR53.Feasible A (markedCost c K) L K T)
    (uniq : Root.NoNeutral A (markedCost c K) L K T)
    (u : BaseForm A K T (a.restrict g.tie.sub) N)
    (v : Rates a J (markedCost c J) L π) (l : X.Perm (a.order (J ∆ K)))
    (h : Reading f d M N X (a.cuts T)) : Check (d-f) α π X := by
  intro Y m z k
  rw [LinearMap.sub_apply,sub_eq_zero]
  by_cases j : Y = []
  · subst Y
    exact h.right.base.trans h.left.base.symm
  obtain ⟨U,y⟩ := Labels.select al e m
  have t := (Labels.value v y).symm.trans_le k
  have r := h.left.test Y (fun _ _ => List.not_mem_nil)
  have a₁ := Classical.byContradiction (p:=f (term F Y.reverse) = 0)
    (fun b' => (not_lt_of_ge t) (positive g.before g.unique g.base y j (r b')))
  rw [a₁]
  by_contra ne
  have a₂ : Height.Feasible N Y := by
    refine h.right.test Y ?_ ne
    intro i b' o
    exact (List.mem_append.mp o).elim (z i b') (fun c' => al.separate T i c' (m.belongs i b'))
  have r' : Y.Perm ((a.restrict g.tie.sub).order U) := y
  have t' := positive post uniq u r' j a₂
  have eq : ∀ i ∈ U, pairFee K (markedCost c K) i = pairFee J (markedCost c J) i := by
    intro i b'
    have o : i ∉ J ∆ K :=
      fun e' => z _ (y.mem_iff.mpr ((leg a i false).mpr b')) (l.mem_iff.mpr ((leg a i false).mpr e'))
    by_cases y₁ : i ∈ J <;> by_cases y₂ : i ∈ K <;>
      simp [mem_symmDiff,pairFee,markedCost,workCost,mark,y₁,y₂] at o ⊢
  rw [sum_congr rfl eq] at t'
  exact (not_lt_of_ge t) t'

end NR15.Lith
