import FastLDMI.Blocking.AxisShift

/-! Dense scalar copies into, and out of, the finite ordering. -/

namespace FastLDMI.Blocking.AxisPivot
open LDMI Finset Emit MM MM.Schur

variable {U K : Type} [Field K] [DecidableEq U] [Fintype U]
    {A : LDMI.Mat U K} {n : ℕ} {B : Sq K n} {s : Finset U}
    {e : U ≃ Fin n} {axis : Axis U}
    {g : Kernels} {ε R T C D : ℝ}

def table (axis : Axis U) (f : U → U → Result K) :=
  fill axis (fun _ => 0) (fun i =>
    let y := fill axis 0 (f i)
    (⟨y.value,1+1+3+y.cost⟩ : Result (U → K)))

omit [Fintype U] in
theorem table_spec (axis : Axis U) (f : U → U → Result K) (A : LDMI.Mat U K) {k : ℕ}
    (a : ∀ i j, (f i j).value = A i j) (w : ∀ i j, (f i j).cost ≤ k) :
    (table axis f).value = A ∧ (table axis f).cost ≤ (20+k)*(axis.len+1)^2 := by
  have g (i) := fill_spec axis 0 (f i) (A i) (a i) (w i)
  let t (i : U) :=
    let y := fill axis 0 (f i)
    (⟨y.value,1+1+3+y.cost⟩ : Result (U → K))
  have c (i) : (t i).cost ≤ 13+(7+k)*axis.len := by
    have := (g i).2
    simp only [t]; omega
  obtain ⟨v,r⟩ := fill_spec axis (fun _ => 0) t A (fun i => (g i).1) c
  refine ⟨v,r.trans ?_⟩
  nlinarith [Nat.zero_le (k*(axis.len+1)^2)]

def write (axis : Axis U) (e : U ≃ Fin n) (B : Sq K n) :=
  table axis (fun i j => ⟨B (e i) (e j),1+1+2⟩)

omit [Fintype U] in
theorem write_spec (axis : Axis U) (e : U ≃ Fin n) (B : Sq K n) :
    (write axis e B).value = unpack e B ∧ (write axis e B).cost ≤ 24*(axis.len+1)^2 :=
  table_spec (k:=4) axis _ _ (fun _ _ => rfl) (fun _ _ => le_rfl)

def packRun (e : U ≃ Fin n) (A : LDMI.Mat U K) :=
  let r := tabulate (.given n) fun i => tabulate (.given n) fun j =>
    (⟨A (e.symm i) (e.symm j),1+1+2⟩ : Result K)
  (⟨Matrix.of r.value,3+r.cost⟩ : Result (Sq K n))

def markRun (e : U ≃ Fin n) (s : Finset U) :=
  tabulate (.given n) fun i => (⟨decide (e.symm i ∈ s),1+1⟩ : Result Bool)

omit [Field K] [Fintype U] [DecidableEq U] in
theorem pack_spec (e : U ≃ Fin n) (A : LDMI.Mat U K) :
    (packRun e A).value = pack e A ∧ (packRun e A).cost ≤ 7*(n+1)^2 := by
  let f := fun i j => (⟨A (e.symm i) (e.symm j),1+1+2⟩ : Result K)
  have h (i) := tabulate_spec (T:=4) (.given n) (f i) (fun _ => le_rfl)
  obtain ⟨v,c⟩ := tabulate_spec (.given n)
    (fun i => tabulate (.given n) (f i)) (fun i => (h i).2)
  simp only [fun i => (h i).1] at v
  unfold f at v c
  simp only [packRun,v]
  exact ⟨rfl,by unfold loopCost at c; nlinarith⟩

omit [Field K] [Fintype U] in
theorem mark_spec (e : U ≃ Fin n) (s : Finset U) :
    (markRun e s).value = mark e s ∧ (markRun e s).cost ≤ 3+5*n := by
  obtain ⟨v,c⟩ := tabulate_spec (T:=2) (.given n)
    (fun i => (⟨decide (e.symm i ∈ s),1+1⟩ : Result Bool)) (fun _ => le_rfl)
  exact ⟨v,c.trans (by unfold loopCost; omega)⟩

end FastLDMI.Blocking.AxisPivot
