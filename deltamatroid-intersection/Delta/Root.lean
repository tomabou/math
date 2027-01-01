module

public import Delta.Recover
public import Delta.Probability

/-! A fixed-width graph representation for the root. Extra coordinates
y = Vx allow even a twisted high-weight element to affect only two
high-degree columns. -/
@[expose] public section

namespace Delta
open Matrix Polynomial View Sum Mode
noncomputable section
variable {F E : Type*} [Field F] [Fintype E] [DecidableEq E]

abbrev Wide (E : Type*) := Pair E ⊕ Pair E

def initialShift (ρ : E → ℕ) : Wide E → ℕ := Sum.elim (ρ ∘ key) 0

omit [DecidableEq E] in
theorem initial_mass (ρ : E → ℕ) : mass (initialShift ρ) = 2 * mass ρ := by
  rw [initialShift, mass_pair]
  have he : mass (0 : Pair E → ℕ) = 0 := by simp [mass]
  rw [he,add_zero,two_mul]
  exact Fintype.sum_sum_type _

theorem cross_mul (V : Matrix (Pair E) (Pair E) F[X]) (d : E → F[X]) :
    cross (1 : Matrix (Pair E) (Pair E) F[X]) d * V = cross V d := by
  have he := combine_mul (0 : Matrix (Pair E) (Pair E) F[X]) 1 0 d V
  rw [Matrix.zero_mul,Matrix.one_mul] at he
  have h (W : Matrix (Pair E) (Pair E) F[X]) :
      combine 0 W 0 d = cross W d := by ext i j : 1; simp [combine]
  rwa [h,h] at he

namespace Input
variable (I : Input E F)

def graph : Matrix (Pair E) (Wide E) F[X] := fromCols 1 (-(I.lowRows.map C))
def yes : Matrix (Pair E) (Wide E) F[X] := fromCols 0 (I.high.map C)
def no (α : E → F) : Matrix (Pair E) (Wide E) F[X] := fromCols (cross 1 (I.mono α)) 0

theorem graph_det (α : E → F) (σ : E → Mode) :
    (stacked I.graph I.yes (I.no α) σ).det = I.D α σ := by
  let U := I.high.map (C : F →+* F[X])
  let V := I.lowRows.map (C : F →+* F[X])
  let Y := cross (1 : Matrix (Pair E) (Pair E) F[X]) (I.mono α)
  have eq : stacked I.graph I.yes (I.no α) σ =
      fromBlocks 1 (-V) (pick 0 Y σ) (pick U 0 σ) := by
    ext (i|i) (j|j) : 1
    · rfl
    · rfl
    · cases h : σ (key i) <;> simp [stacked,yes,no,Y,pick,h]
    · cases h : σ (key i) <;> simp [stacked,yes,no,U,pick,h]
  let _ : Invertible (1 : Matrix (Pair E) (Pair E) F[X]) := invertibleOne
  rw [eq,det_fromBlocks₁₁,det_one,one_mul,invOf_one, Matrix.mul_one,
    Matrix.mul_neg,sub_neg_eq_add, pick_mul, Matrix.zero_mul]
  have hy : Y * V = cross V (I.mono α) := cross_mul _ _
  rw [hy]
  unfold D global
  congr 1
  ext i j : 1
  cases h : σ (key i) <;> simp [pick, h, U, V]

theorem linked_graph (α : E → F) : linked I.graph I.yes (I.no α) = I.ψ α := by
  funext σ
  rw [linked, I.graph_det]
  rfl

theorem graph_bound (ρ : E → ℕ) : Bound I.graph 0 (initialShift ρ) := by
  rintro i (j|j) _
  · by_cases hi : i = j <;> simp [graph,hi]
  · simp [graph]

theorem yes_bound (ρ : E → ℕ) : Bound I.yes 0 (initialShift ρ) := by
  rintro i (j|j) _ <;> simp [yes]

omit [DecidableEq E] [Fintype E] in
theorem mono_degree (α : E → F) (i : E) : (I.mono α i).natDegree ≤ I.rho i :=
  (natDegree_mul_C_le _ _).trans (natDegree_X_pow _).le

omit [Fintype E] in
theorem no_bound (α : E → F) : Bound (I.no α) 0 (initialShift I.rho) := by
  rintro (i|i) (j|j)
  · by_cases hj : inr i = j
    · subst j
      intro _
      simpa [no,cross,initialShift,key] using I.mono_degree α i
    · simp only [no,fromCols_apply_inl,cross,of_apply,elim_inl, Matrix.one_apply_ne hj,mul_zero]
      exact Fits.zero
  · exact Fits.zero
  · by_cases hj : inl i = j
    · subst j
      intro _
      simpa [no,cross,initialShift,key] using I.mono_degree α i
    · simp only [no,fromCols_apply_inl,cross,of_apply,elim_inr, Matrix.one_apply_ne hj,mul_zero,neg_zero]
      exact Fits.zero
  · exact Fits.zero

/-- The fixed-label specification, with sets decoded to the original signs. -/
def TrialOK (α : E → F) (o : Option (Finset E)) :=
  (o = none ↔ I.D α star = 0) ∧ ∀ Z, o = some Z →
    I.Feas Z ∧ ↑(2 * I.loss (I.decode Z)) ≤ I.ψ α star

theorem trial_none {α : E → F} (h : I.D α star = 0) : I.TrialOK α none :=
  ⟨iff_of_true rfl h, fun _ he => nomatch he⟩

theorem trial_some {α : E → F} (U : Finset E) (h : I.D α star ≠ 0)
    (hle : I.ψ α (done U) ≤ I.ψ α star) : I.TrialOK α (some (I.decode U)) := by
  have hn : I.D α (done U) ≠ 0 := ord_ne_top.mp (ne_top_of_le_ne_top (ord_ne_top.mpr h) hle)
  refine ⟨iff_of_false (by simp) h,?_⟩
  rintro Z he
  cases he
  rw [decode_decode]
  exact ⟨((I.end_ne_zero _ _).mp hn).1,(I.end_ord hn).symm.le.trans hle⟩

variable {I} {α : E → F} {o : Option (Finset E)}

theorem TrialOK.sound (h : I.TrialOK α o) : I.Sound o := fun Z e => (h.2 Z e).1

theorem TrialOK.success {U : Finset E} (h : I.TrialOK α o) (hu : I.MinLoss U)
    (good : I.ψ α star = ↑(2*I.loss U)) : I.Success o := by
  cases o with
  | none =>
    have z := h.1.mp rfl
    exact False.elim (ord_ne_top.mp (good.trans_ne (ENat.natCast_ne_top _)) z)
  | some Z =>
    obtain ⟨hz,hc⟩ := h.2 Z rfl
    have hh : 2*I.loss (I.decode Z) ≤ 2*I.loss U := Nat.cast_le.mp (hc.trans good.le)
    have hopt := I.optimal_of_le hu (V := I.decode Z) (by simpa) (by omega)
    simpa [Success] using (I.minLoss_iff _).mp hopt

end Input
end
end Delta
