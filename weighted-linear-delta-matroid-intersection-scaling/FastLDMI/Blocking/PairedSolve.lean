import FastLDMI.Blocking.PairedCode

/-! Verification for the involution-indexed maximum procedure. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Paired
open LDMI Finset MM
noncomputable section

variable {U K : Type} [DecidableEq U] [Fintype U] [Field K] [DecidableEq K]
    {A : LDMI.Mat U K} {m : U → U} {term t s B : Finset U}
    {axis : Axis U} {x y : Axes U U} {i : U}



variable {g : Kernels} {ε X Y C D E : ℝ} {cap : ℕ}

theorem table_spec :
    (table axis A term m).value = expand A term m ∧
    (table axis A term m).cost ≤ 37 * (Fixed.width U U)^2 := by
  have h1 (x : Axes U U) : (Cells.project m x).value = proj m x := by
    rcases x with i | (i|i) <;> rfl
  have h2 (x : Axes U U) : (Cells.valid term x).value = valid term x := by
    rcases x with i | (i|i) <;> simp [Cells.valid,Cells.branch,valid,Cells.atMask,Cells.neg]
  have hv (x y) : (Cells.expand A term m x y).value = expand A term m x y := by
    simp only [Cells.expand,Cells.choose,Cells.conj,Cells.lookup,h1,h2,expand]
    split <;> rfl
  have hh := AxisPivot.table_spec (axis.sum (axis.sum axis)) _ _ hv (Cells.expand_cost A term m)
  rw [Axis.length_eq] at hh
  exact hh

theorem gather_spec (h : Involution term m) (ht : t ⊆ term)
    (hs : ∀ i ∈ s, i ∉ term) :
    (gather axis term m t s).value = support m t s ∧
    (gather axis term m t s).cost ≤ 40 * (axis.len+1) := by
  let f := Cells.gather t s term m
  obtain ⟨hx,hc⟩ := Cells.mask_spec axis f (k:=9) (fun i => (Cells.gather_cost t s term m i).le)
  refine ⟨?_, hc.trans (by omega)⟩
  ext i
  change i ∈ (Cells.mask axis f).value ↔ _
  rw [support_iff h ht hs, hx]
  simp [f,Cells.gather,Cells.disj,Cells.atMask,Cells.atMate,Cells.conj,Cells.neg,or_assoc]

private theorem overhead {x z a : ℕ} (hx : x ≤ 37*(3*a+1)^2)
    (hz : z ≤ 40*(a+1)) : x+z+6 ≤ 1000*(3*a+1)^2 := by
  nlinarith

theorem capped_spec (hg : Realizes g ε X Y C D) (axis : Axis U)
    (hE : 0 < E) (he : ∀ n : ℕ, 0 < n → ((Fixed.levels n:ℝ)+1) ≤ E * (n:ℝ)^ε)
    (h : Involution term m) (hA : Alt A) (cap : ℕ) :
    let r := capped g axis A term m cap
    Done A term m cap r.value ∧
      ((r.cost+2:ℕ):ℝ) ≤ standardRate Y C D E ε * ((axis.len+1:ℕ):ℝ)^((5:ℝ)/2+2*ε) := by
  obtain ⟨xv, xc⟩ := table_spec (axis:=axis) (A:=A) (term:=term) (m:=m)
  obtain ⟨hy,yc⟩ := Fixed.solve_spec hg axis axis
    (expand_alt (term:=term) (m:=m) hA) term cap he
  obtain ⟨ht,hs⟩ := alloc_of_reg hy.regular
  obtain ⟨zv,zc⟩ := gather_spec (axis:=axis) h ht hs
  simp only [capped,xv,zv]
  refine ⟨from_fixed h hy,?_⟩
  have hw : Fixed.width U U = 3*axis.len + 1 := by
    rw [Fixed.width_eq, Axis.length_eq]
    omega
  refine cost_le hg hE (Nat.succ_pos _) (by omega) ?_ yc
  rw [hw] at xc ⊢
  exact overhead xc zc

theorem maximum_spec (hg : Realizes g ε X Y C D) (axis : Axis U)
    (hE : 0 < E) (he : ∀ n : ℕ, 0 < n → ((Fixed.levels n:ℝ)+1) ≤ E * (n:ℝ)^ε)
    (h : Involution term m) (hA : Alt A) :
    let r := maximum g axis A term m
    Feasible A term m r.value ∧ Maximal A term m r.value.1 ∧
      (r.cost:ℝ) ≤ standardRate Y C D E ε * ((axis.len+1:ℕ):ℝ)^((5:ℝ)/2+2*ε) := by
  obtain ⟨hy,hc⟩ := capped_spec hg axis hE he h hA (axis.len+1)
  refine ⟨hy.toFeasible, hy.optimal ?_,hc⟩
  have h1 := hy.cards
  have h2 := Finset.card_le_univ (capped g axis A term m (axis.len+1)).value.1
  rw [← Axis.length_eq axis] at h2
  omega

end
end FastLDMI.Blocking.Paired
