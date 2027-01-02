import NR15.Tier.StudyFlip

/-! Restrict a physical solution to the old pairs and quotient
all previous private columns at once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew Chart Matrix Finset Classical
variable {F : Type} [Field F] {r p h : ℕ}
  {Y : Mat F (r+h+h) (p+h)} {J : Selection p} {C : Chart.Form F p}
  {B : Chart.Form F (p+h)} {U : Change F (p+h)} {d : Marks F}

def down (p : ℕ) (i : Axis h) : Axis (p+h) := (Fin.natAdd p i.1,i.2)
def split (p h : ℕ) : Axis p ⊕ Axis h ≃ Axis (p+h) :=
  (Equiv.sumProdDistrib (Fin p) (Fin h) Bool).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _))

theorem quotient_zero {z : Axis (p+h) → F} (t : Y *ᵥ z = 0) :
    inside Y (z ∘ up h) ∈ aux Y := by
  rw [← col_sum,← (split p h).sum_comp (fun i => z i • Y.col i),Fintype.sum_sum_type] at t
  change inside Y (z ∘ up h) + (∑ j, z (down p j) • Y.col (down p j)) = 0 at t
  rw [eq_neg_of_add_eq_zero_left t]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Chart.mem_aux Y j.1 j.2))

theorem closed (p h : ℕ) : NR15.Trace.Closed pairTag pairTag (up (p:=p) h) := by
  refine ⟨?_,?_,?_⟩
  · exact fun i k q => Prod.ext (Fin.ext (congrArg (fun i => i.1.val) q)) (congrArg (fun i : Axis (p+h) => i.2) q)
  · exact fun i k q => Prod.ext (Fin.ext (congrArg (fun i => i.1.val) q)) rfl
  intro i k q
  exact ⟨(i.1,k.2),Prod.ext (Prod.mk.inj q).1 rfl⟩

theorem shown (q : Shows d U) : Shows d ((closed p h).axes U) := by
  intro x
  change applyMarks d x = U.vec (embed (up h) x) ∘ up h
  rw [← q]
  funext ⟨i,b⟩
  change _ = run (d i.val) (embed (up h) x (up h (i,false)))
    (embed (up h) x (up h (i,true))) b
  rw [embed_at (closed p h).inj,embed_at (closed p h).inj]
  rfl

theorem restrict_coeff (x y : Axis (p+h) → F) :
    coeff (withExtra J h) x y ∘ up h = coeff J (x ∘ up h) (y ∘ up h) := by
  funext ⟨i,b⟩
  simp [coeff,withExtra,up]

theorem project (t : Represents (rewriteMat Y U) (withExtra J h) B)
    (q : Shows d U) :
    Chart.Quotient Y J
      (NR15.Trace.changed (B.submatrix (up h) (up h)) (change (shown q) J).inv) := by
  let V := change (shown q) J
  let R := B.submatrix (up h) (up h)
  let Z := NR15.Trace.changed R V.inv
  intro x
  let z := embed (up h) (V.vec x)
  have h₀ := t z
  rw [rewrite_mul] at h₀
  have v := quotient_zero h₀
  have g : (U.vec.symm (coeff (withExtra J h) z (B *ᵥ z))) ∘ up h =
      coeff J x (Z *ᵥ x) := by
    apply ((closed p h).axes U).vec.injective
    rw [(closed p h).vec,U.vec.apply_symm_apply,restrict_coeff,← change_vec (shown q)]
    have e : V.cov (Z *ᵥ x) = R *ᵥ V.vec x := by
      have y := NR15.Trace.same V.inv R (V.vec x)
      change Z *ᵥ V.vec.symm (V.vec x) = V.cov.symm (R *ᵥ V.vec x) at y
      rw [V.vec.symm_apply_apply] at y
      rw [y,V.cov.apply_symm_apply]
    have w : z ∘ up h = V.vec x := funext (embed_at (closed p h).inj _)
    rw [w,NR15.Trace.action_sub]
    exact congrArg (coeff J (V.vec x)) e.symm
  rw [g] at v
  exact v

end NR15.Tier.Study
