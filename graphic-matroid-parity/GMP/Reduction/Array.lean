import GMP.Reduction.Array.Bits

/-!
# Uniform reduction of the public scalar-cost problem

This module eliminates all preprocessing and input multiplicity
hypotheses from a reduced solver theorem. A solver only has to handle
positive dimensions satisfying n ≤ 4m and m ≤ n⁴. No input-specific
program or certificate is supplied to the reduction.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

def importSolver (p : GMP.Solver) : Solver :=
  fun x => Cost.bind (p.run x) importBits

def publicSolver (p : GMP.Solver) : GMP.Solver where
  run x := Cost.bind (wrap (importSolver p) x) exportBits
  checked := Checked.pipe (checkedWrap (.pipe p.checked checkedImport)) checkedExport

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) (p : GMP.Solver)

def Correct (z : Run (Array Bool)) :=
  z.1.size = m ∧ G.Maximum (GMP.decode m z.1)

theorem importSolver_spec (h : Correct G (p.run (encode G))) :
    Solves G (importSolver p (encode G)).1 ∧
      (importSolver p (encode G)).2 ≤ (p.run (encode G)).2 + 6+9*m := by
  obtain ⟨r,c⟩ := import_spec h.1
  exact ⟨⟨_,r,h.2⟩,by rw [importSolver,Cost.bind_cost]; omega⟩

theorem exportSolver_spec {z : Run (Array ℕ)} (h : Solves G z.1) :
    Correct G (Cost.bind z exportBits) ∧
    (Cost.bind z exportBits).2 ≤ z.2+6+10*m := by
  obtain ⟨J,r,hJ⟩ := h
  obtain ⟨eq,c⟩ := export_spec r
  rw [Correct,Cost.bind_val,Cost.bind_cost,eq,GMP.size_mask,GMP.decode_mask]
  exact ⟨⟨rfl,hJ⟩,by omega⟩

def reducedTime :=
  if G.retained.card = 0 then 0 else (p.run (encode G.pack.reduced)).2

/-- Exact public bit-mask interface. All operations of the wrapper
outside the reduced call take at most 131 + 65n + 636m units. -/
theorem publicSolver_spec
    (ok : 0 < G.retained.card → Correct G.pack.reduced (p.run (encode G.pack.reduced))) :
    Correct G ((publicSolver p).run (encode G)) ∧
    ((publicSolver p).run (encode G)).2 ≤ 131+65*n+636*m+reducedTime G p := by
  have inst := fun (hk : 0 < G.retained.card) =>
    importSolver_spec G.pack.reduced p (ok hk)
  have overhead : subcost G (importSolver p) ≤ reducedTime G p + 6+9*m := by
    rw [subcost,reducedTime]
    by_cases he : G.retained.card = 0
    · rw [ite_eq_left he,ite_eq_left he]
      exact Nat.zero_le _
    rw [ite_eq_right he,ite_eq_right he]
    exact (inst (Nat.pos_of_ne_zero he)).2.trans (by have := G.retained_le; omega)
  obtain ⟨good,cost⟩ := wrap_spec G (importSolver p) (fun hk => (inst hk).1)
  obtain ⟨ans,extra⟩ := exportSolver_spec G (z := wrap (importSolver p) (encode G)) good
  exact ⟨ans,extra.trans (by omega)⟩

/-- The sole implementation obligation for the reduced solver. -/
def Reduced (C : ℝ) : Prop :=
  ∀ a k, 0 < a → 0 < k → a ≤ 4*k → k ≤ a^4 →
    ∀ H : Instance (Fin a) (Fin k),
    Correct H (p.run (encode H)) ∧ ((p.run (encode H)).2 : ℝ) ≤ C * Time.core a k

noncomputable def factor (C : ℝ) : ℝ :=
  636 * (1 + 2 / Real.log 2) + C * (2 / Real.log 2)

theorem factor_ge {C : ℝ} (hC : 0 ≤ C) : 636 ≤ factor C := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 ≤ 2 / Real.log 2 := by positivity
  unfold factor
  linarith only [hx,mul_nonneg hC hx]

theorem reduction_bound {C : ℝ} (hC : 0 ≤ C)
    (work : (reducedTime G p : ℝ) ≤ C * Time.core n m) :
    ((131+65*n+636*m+reducedTime G p : ℕ) : ℝ) ≤ factor C * GMP.allowance n m := by
  have base := factor_ge hC
  by_cases hn : 0 < n
  · rw [GMP.allowance_pos hn]
    have hm : (m : ℝ) ≤ m * Time.W n :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (Time.W_one hn)
    have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_left (Time.core_le_target hn m) hC
    unfold factor
    push_cast
    linarith only [hm,one,Time.setup_le_target hn m,work,h]
  have hn0 := Nat.eq_zero_of_not_pos hn
  have hm0 : m = 0 := by
    by_contra ne
    have v := (G.edge (⟨0,Nat.pos_of_ne_zero ne⟩,false)).1.isLt
    omega
  have time : (reducedTime G p : ℝ) ≤ 0 := by
    simpa [Time.core,hm0] using work
  simp only [GMP.allowance,hn0,ite_true,hm0]
  push_cast
  linarith only [base,time]

theorem publicSolver_solves {C : ℝ} (hC : 0 ≤ C) (h : Reduced p C) :
    GMP.Solves (publicSolver p) := by
  rw [GMP.solves_iff]
  refine ⟨factor C,le_trans (by norm_num) (factor_ge hC),?_⟩
  intro n m G
  have inst := fun (hk : 0 < G.retained.card) =>
    h _ _ (G.active_pos hk) hk G.active_le_four G.retained_le_fourth G.pack.reduced
  obtain ⟨good,cost⟩ := publicSolver_spec G p (fun hk => (inst hk).1)
  refine ⟨good.1,good.2,(Nat.cast_le.mpr cost).trans (reduction_bound G p hC ?_)⟩
  rw [reducedTime]
  split
  · rw [Nat.cast_zero]
    exact mul_nonneg hC (Time.core_nonneg n m)
  · next ne =>
    exact (inst (Nat.pos_of_ne_zero ne)).2.trans
      (mul_le_mul_of_nonneg_left (Time.core_mono G.active_le G.retained_le) hC)

theorem target_of_reduced {C : ℝ} (hC : 0 ≤ C) (h : Reduced p C) : GMP.Target :=
  ⟨publicSolver p,publicSolver_solves p hC h⟩

end GMP.Reduction.ArrayCode
