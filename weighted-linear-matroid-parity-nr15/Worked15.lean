import NR15

/-!
Adapted from NR53/Worked.lean. These are deductions from the new
main theorem. They do not evaluate a compiled parity solver.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Examples
open NR53 NR53.Phase Finset

/-!
原稿冒頭の 4 行・3 対の例に、主定理を直接適用する。元の対番号 0, 1, 2 に対し、
列は (e₁,e₂), (e₁,e₃), (e₂,e₄)、重みは順に 5, 3, 3 である。
`unitRow` は対順での非零成分の行番号を 0 始まりで与える。
`adjacentPairs` は原稿の列順、`π` は入力での任意の列配置を表す。
-/

def unitRow : Fin 6 → Fin 4 := ![0,1,0,2,1,3]

def adjacentPairs : Fin 3 × Bool ≃ Fin 6 where
  toFun j := (![0,2,4] j.1 : Fin 6) + if j.2 then 1 else 0
  invFun i := (![0,0,1,1,2,2] i, decide (i.val % 2 = 1))
  left_inv := by decide
  right_inv := by decide

variable (F : Type) [Field F] (π : Fin 3 × Bool ≃ Fin 6)

/-- 入力の第 j 列は、π の逆写像で求めた対番号と対内の位置に対応する。 -/
def originalColumns : Matrix (Fin 4) (Fin 6) F :=
  Matrix.of fun i j => (Pi.single (unitRow (adjacentPairs (π.symm j))) 1 : Fin 4 → F) i

def originalWeights : Fin 3 → ℤ := ![5,3,3]

def originalData := Paired.data (originalColumns F π) originalWeights π

private def positions (J : Selection 3) (j : ↥J × Bool) : Fin 4 :=
  unitRow (adjacentPairs (j.1.val,j.2))

/-- 単位ベクトルの列族は、非零成分の行番号に重複がないときに限り線形独立である。 -/
private theorem free_positions (J : Selection 3) :
    Free ((originalColumns F π).submatrix id π) J ↔
      Function.Injective (positions J) := by
  have cols : (selected ((originalColumns F π).submatrix id π) J).col =
      (fun i => (Pi.single i 1 : Fin 4 → F)) ∘ positions J := by
    funext j i
    simp [selected, Matrix.col, originalColumns, positions]
  rw [free_iff, cols]
  exact ⟨fun lin => lin.injective.of_comp,
    (Pi.linearIndependent_single_one (Fin 4) F).comp _⟩

/-- 対 0 の列の値 e₁ と e₂ は、それぞれ対 1 と対 2 にも現れる。対 1 と対 2 の 4 列は
標準基底を並べ替えたもので、重み 6 を達成する唯一の最適解を与える。 -/
theorem unique_optimum {J : Selection 3}
    (h : Optimal ((originalColumns F π).submatrix id π) originalWeights J) :
    J = {1,2} := by
  have feasible : Free ((originalColumns F π).submatrix id π) {1,2} :=
    (free_positions F π _).mpr (by decide)
  have six : (6 : ℤ) ≤ value originalWeights J := by
    rw [show (6 : ℤ) = value originalWeights {1,2} by decide]
    exact h.2 _ feasible
  -- 8 個の対集合について判定するのは、行番号の重複と重みの条件だけである。
  have only : ∀ K : Selection 3, Function.Injective (positions K) →
      6 ≤ value originalWeights K → K = {1,2} := by decide
  exact only J ((free_positions F π J).mp h.1) six

/-- The first two pairs tie. Pair 2 has strictly negative weight. -/
def tiedWeights : Fin 3 → ℤ := ![3,3,-2]

/-- Either of the two positive singleton choices is optimal. -/
theorem tied_optima (J : Selection 3) :
    Optimal ((originalColumns F π).submatrix id π) tiedWeights J ↔
      J = {0} ∨ J = {1} := by
  have feasible : Free ((originalColumns F π).submatrix id π) {0} :=
    (free_positions F π _).mpr (by decide)
  have only : ∀ K : Selection 3, Function.Injective (positions K) →
      3 ≤ value tiedWeights K → K = {0} ∨ K = {1} := by decide
  have upper : ∀ K : Selection 3, Function.Injective (positions K) →
      value tiedWeights K ≤ 3 := by decide
  constructor
  · intro h
    apply only J ((free_positions F π J).mp h.1)
    exact h.2 _ feasible
  rintro (rfl | rfl)
  · exact ⟨feasible,fun K hk => upper K ((free_positions F π K).mp hk)⟩
  · exact ⟨(free_positions F π _).mpr (by decide),
      fun K hk => upper K ((free_positions F π K).mp hk)⟩

variable [DecidableEq F] (ε : ℝ) (pos : 0 < ε)

/-- These three witnesses are chosen before either the weights or the
permutation of the columns. -/
def solver := (weighted_linear_matroid_parity F ε pos).choose
def coefficient := (weighted_linear_matroid_parity F ε pos).choose_spec.choose
def degree := (weighted_linear_matroid_parity F ε pos).choose_spec.choose_spec.choose

def limit (W : ℕ) : ℝ :=
  (coefficient F ε pos : ℝ) * 6 * (4 : ℝ) ^ ((3 : ℝ)/2 + ε) *
    (logFactor 10 : ℝ)^(degree F ε pos) * (logFactor W : ℝ)

/-- Preserve both the time bound and the audit of the original run. -/
theorem checked (w : Fin 3 → ℤ) (W : ℕ) (bound : ∀ i, (w i).natAbs ≤ W) :
    let p := solver F ε pos
    let x := Paired.data (originalColumns F π) w π
    let z := p.run 0 x
    Optimal ((originalColumns F π).submatrix id π) w
      (univ.filter fun i : Fin 3 => z.val i.val) ∧
    p.Returns x z.val z.ticks ∧ p.Audited 0 x ∧ (z.ticks : ℝ) ≤ limit F ε pos W := by
  have allInputs := (weighted_linear_matroid_parity F ε pos).choose_spec.choose_spec.choose_spec.2
  obtain ⟨⟨y,t⟩, ⟨run,audit,rank,best,_,cost⟩, _⟩ :=
    allInputs 4 3 6 (originalColumns F π) w π W bound
  have h : Optimal ((originalColumns F π).submatrix id π) w
      (univ.filter fun i : Fin 3 => y i.val) := ⟨rank,best⟩
  have g : (t : ℝ) ≤ limit F ε pos W := by
    rw [ite_eq_right (by decide : ¬(4 = 0 ∨ 6 = 0))] at cost
    exact cost
  have hv : ((solver F ε pos).run 0 (Paired.data (originalColumns F π) w π)).val = y := run.2.1
  have ht : ((solver F ε pos).run 0 (Paired.data (originalColumns F π) w π)).ticks = t := run.2.2
  dsimp only
  rw [hv, ht]
  exact ⟨h,run,audit,g⟩

/-- With weights 5, 3, 3 the unique optimum has weight 6. -/
theorem fast_example :
    let p := solver F ε pos
    let x := originalData F π
    let z := p.run 0 x
    (List.range 3).map z.val = [false,true,true] ∧
    p.Returns x z.val z.ticks ∧ p.Audited 0 x ∧ (z.ticks : ℝ) ≤ limit F ε pos 5 := by
  obtain ⟨opt,cost⟩ := checked F π ε pos originalWeights 5 (by decide)
  have eq := unique_optimum F π opt
  refine ⟨?_, cost⟩
  let y := ((solver F ε pos).run 0 (Paired.data (originalColumns F π) originalWeights π)).val
  have a : y 0 = false := by simpa using Finset.ext_iff.mp eq 0
  have b : y 1 = true := by simpa using Finset.ext_iff.mp eq 1
  have c : y 2 = true := by simpa using Finset.ext_iff.mp eq 2
  change [y 0,y 1,y 2] = _
  rw [a,b,c]

/-- The same solver gives exactly one of the two optimal masks, with
no assumption on how it breaks ties. -/
theorem tied_example :
    let p := solver F ε pos
    let x := Paired.data (originalColumns F π) tiedWeights π
    let z := p.run 0 x
    let bits := (List.range 3).map z.val
    (bits = [true,false,false] ∨ bits = [false,true,false]) ∧
    p.Returns x z.val z.ticks ∧ p.Audited 0 x ∧ (z.ticks : ℝ) ≤ limit F ε pos 3 := by
  obtain ⟨opt,cost⟩ := checked F π ε pos tiedWeights 3 (by decide)
  refine ⟨?_, cost⟩
  let y := ((solver F ε pos).run 0 (Paired.data (originalColumns F π) tiedWeights π)).val
  change [y 0,y 1,y 2] = _ ∨ [y 0,y 1,y 2] = _
  rcases (tied_optima F π _).mp opt with eq | eq
  · have a : y 0 = true := by simpa using Finset.ext_iff.mp eq 0
    have b : y 1 = false := by simpa using Finset.ext_iff.mp eq 1
    have c : y 2 = false := by simpa using Finset.ext_iff.mp eq 2
    exact Or.inl (by rw [a,b,c])
  · have a : y 0 = false := by simpa using Finset.ext_iff.mp eq 0
    have b : y 1 = true := by simpa using Finset.ext_iff.mp eq 1
    have c : y 2 = false := by simpa using Finset.ext_iff.mp eq 2
    exact Or.inr (by rw [a,b,c])

#print axioms fast_example
#print axioms tied_example

end NR15.Examples
