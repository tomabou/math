import NR53.Main

namespace NR53.Examples
open NR53 Finset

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

variable [DecidableEq F]

/-- `Exists.choose_spec h` が与える同じプログラムの全入力に対する保証を使う。 -/
theorem answer_of_paper {ε : ℝ} (h : Paired.Paper F ε) :
    (List.range 3).map ((Exists.choose h).run 0 (originalData F π)).val = [false,true,true] := by
  obtain ⟨_,_,_,allInputs⟩ := Exists.choose_spec h
  obtain ⟨⟨y,t⟩, ⟨run,_,rank,best,_⟩, _⟩ :=
    allInputs 4 3 6 (originalColumns F π) originalWeights π 5 (by decide)
  have hj := unique_optimum F π (J := univ.filter fun i : Fin 3 => y i.val) ⟨rank,best⟩
  have b₀ : y 0 = false := by simpa using Finset.ext_iff.mp hj 0
  have b₁ : y 1 = true := by simpa using Finset.ext_iff.mp hj 1
  have b₂ : y 2 = true := by simpa using Finset.ext_iff.mp hj 2
  have out : ((Exists.choose h).run 0 (originalData F π)).val = y := run.2.1
  rw [out]
  change [y 0,y 1,y 2] = _
  rw [b₀,b₁,b₂]

/-- 任意の体、列配置、正の ε に対し、主定理のプログラムが返す元の対番号順の答え。 -/
theorem fast_example (ε : ℝ) (pos : 0 < ε) :
    let p := (weighted_linear_matroid_parity F ε pos).choose
    (List.range 3).map (p.run 0 (originalData F π)).val = [false,true,true] :=
  answer_of_paper F π (weighted_linear_matroid_parity F ε pos)

end NR53.Examples
