import NR53.TieLabBasisMove
import NR53.DunlinBasisRow
import NR53.UncutBasis
import NR53.SwapPort

/-! Expand one row at a time inside the tested domain and eliminate repeated axes by alternation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {X Y₀ : List (Fin n)} {u₀ : Ext F (Fin n → F) →ₗ[F] F}

theorem distinct_term (h : Wedge.term F X ≠ 0) : X.Nodup := by
  induction X with
  | nil => exact .nil
  | cons i X ih =>
    change basisElt F i * Wedge.term F X ≠ 0 at h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (fun e => h (by rw [e,mul_zero]))⟩
    intro t
    obtain ⟨c,b⟩ := term_perm (F:=F) (List.perm_cons_erase t)
    apply h
    rw [b,mul_smul_comm]
    change c • (gen F (axis F i) * (gen F (axis F i) * Wedge.term F (X.erase i))) = _
    rw [← mul_assoc,gen_self,zero_mul,smul_zero]

theorem expand_word (t : Internal (fun i => i ∈ W) G)
    (m : ∀ i ∈ X, i ∈ W)
    (v : u₀ (Wedge.push (colsMap G) (Wedge.term F X)) ≠ 0) :
    ∃ Y : List (Fin n), Y.length = X.length ∧ (∀ i ∈ Y, i ∈ W) ∧ u₀ (Wedge.term F Y) ≠ 0 := by
  induction X generalizing u₀ with
  | nil => exact ⟨[],rfl,by simp,by simpa [Wedge.term,word] using v⟩
  | cons i X ih =>
    have h := m i (List.mem_cons_self ..)
    change u₀ (Wedge.push (colsMap G) (gen F (axis F i) * Wedge.term F X)) ≠ 0 at v
    rw [map_mul,push_gen,colsMap_axis G i] at v
    have e : G i = ∑ j, G i j • axis F j := by
      ext j
      exact (embed_at (f:=id) Function.injective_id (G i) j).symm
    rw [e,map_sum,Finset.sum_mul,map_sum] at v
    obtain ⟨j,_,z⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    rw [map_smul,smul_mul_assoc,map_smul] at z
    have a : G i j ≠ 0 := fun x => z (by rw [x,zero_smul])
    have nz : u₀ (basisElt F j * Wedge.push (colsMap G) (Wedge.term F X)) ≠ 0 :=
      fun x => z (by rw [basisElt] at x; rw [x,smul_zero])
    let f : Ext F (Fin n → F) →ₗ[F] F :=
      u₀.comp (LinearMap.mul F _ (basisElt F j))
    obtain ⟨Y,ℓ,d,b⟩ := ih (u₀:=f) (fun i q => m i (List.mem_cons_of_mem _ q)) nz
    refine ⟨j::Y,by simp [ℓ],?_,b⟩
    intro k r
    rcases List.mem_cons.mp r with rfl|r
    · exact (t i _ a).mp h
    exact d _ r

/-! A nonzero exterior evaluation in top degree uses precisely the original set of axes. -/
theorem pushed_nonzero (t : Internal (fun i => i ∈ W) G)
    (z : X.Nodup) (m : {i | i ∈ X} = W)
    (v : u₀ (Wedge.push (colsMap G) (Wedge.term F X)) ≠ 0) :
    u₀ (Wedge.term F X) ≠ 0 := by
  obtain ⟨Y,l,b,g⟩ := expand_word t (fun i h => (Set.ext_iff.mp m i).mp h) v
  have a := distinct_term (F:=F) (X:=Y) (fun h => g (by rw [h,map_zero]))
  have s : Y.toFinset ⊆ X.toFinset :=
    fun i h => List.mem_toFinset.mpr ((Set.ext_iff.mp m i).mpr (b _ (List.mem_toFinset.mp h)))
  have e := Finset.eq_of_subset_of_card_le s (by
    rw [List.toFinset_card_of_nodup a,List.toFinset_card_of_nodup z,l])
  have y := (List.perm_ext_iff_of_nodup a z).mpr (fun i => by
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp e i)
  obtain ⟨c,f⟩ := term_perm (F:=F) y
  exact fun h => g (by rw [f,map_smul,h,smul_zero])

/-! Invariance of every represented basis under invertible independent coordinate changes on pairs. No nonzero vacuum is assumed. -/
theorem undo_word (h : IsUnit G) (x : Ext F (Fin n → F)) :
    Wedge.push (colsMap G) (Wedge.push (colsMap (G⁻¹ : Matrix (Fin n) (Fin n) F)) x) = x := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mp h
  have f (v : Fin n → F) : colsMap G (colsMap (G⁻¹ : Matrix (Fin n) (Fin n) F) v) = v := by
    simp only [colsMap,Matrix.toLin'_apply]
    change Gᵀ *ᵥ ((G⁻¹)ᵀ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,Matrix.nonsing_inv_mul _ u,
      Matrix.transpose_one,Matrix.one_mulVec]
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | left a x ih => rw [map_mul,map_mul,ih,push_gen,push_gen,f]

theorem BasisMove.row (v : BasisMove a G)
    (h : Branched.Represents A U S a u₀) :
    Branched.Represents A U S a (u₀.comp (Wedge.push (colsMap G)).toLinearMap) := by
  intro V T s X b m
  have t : Internal (fun i => i ∈ a.domain V T) G := by
    intro i j g
    rcases v.group i j g with rfl|⟨k,c,d,rfl,rfl⟩
    · rfl
    exact propext ((on_pair _ _ _ _ _).trans (on_pair _ _ _ _ _).symm)
  rw [← h V T s X b m]
  refine ⟨pushed_nonzero t b m,fun w => ?_⟩
  apply pushed_nonzero (internal_inverse t) b m
  simpa only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,undo_word v.unit] using w

end NR53.Repair.Actual.Forest
