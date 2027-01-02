import NR15.Root.Anchor

/-! Reading only the adjacency of the current frontier. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}

abbrev Markers (F : Type) := Stencil F × Mem Bool × Stack
def Entry : Row (Markers F × ℕ) ℕ := fun z y t =>
  1 ≤ t ∧ ((contact z.1.1 z.2).1:ℝ) ≤ t ∧
    y = pick z.1.2.1 (contact z.1.1 z.2) z.2

def Anchors : Row (Markers F) (Mem ℕ) :=
  MapOn (fun x => x.2.2) (fun _ _ => 0) Entry

theorem pay_entry : Bill F (Entry (F:=F)) := by
  apply Bill.uniform
  intro J a b T h
  have g : Budget T := fun i => (h i).1
  let l := fun z : Markers F × ℕ => contact z.1.1 z.2
  let t := fun z : (Markers F × ℕ) × ℕ => !z.1.1.2.1 z.2
  have v := Stack.paid_take (F:=F) a (x:=l) (p:=t) (by unfold l; circuit)
    (by unfold t; circuit) g (fun i => (h i).2.1)
  exact ((Paid.input.pair v).thenFixed
    (show Fixed F (fun z : (Markers F × ℕ) × Stack =>
        if z.2.1 = 0 then z.1.2 else z.2.top) by circuit)
    g).congr (fun i => (h i).2.2.symm)

theorem pay_anchors : Bill F (Anchors (F:=F)) :=
  pay_map (by circuit) (by circuit) pay_entry

theorem Valid.anchors (p : Valid K L δ e χ x μ A)
    (g : Stack.Lists u ((rim (edges K δ) A).image e)) (m : Mem Bool) :
    Anchors (x,m,u) (choices x m u) (1+units x μ e (rim (edges K δ) A)) := by
  let v := fun i => pick m (contact x i) i
  let c := fun i => (unit x μ i:ℝ)
  refine ⟨by simp,Stack.fill u (fun _ => 0) v,fun i => c (u.2 i),rfl,rfl,?_,?_⟩
  · intro k t
    obtain ⟨i,y,h⟩ := mem_image.mp (g.get t)
    have a : 1 ≤ c (u.2 k) := by
      unfold c unit; simp only [Nat.cast_add,Nat.cast_one]; linarith
    have b : ((contact x (u.2 k)).1:ℝ) ≤ c (u.2 k) := by
      have z := p.width i (rim_sub _ _ y) i (rim_sub _ _ y) rfl
      rw [← h]
      exact Nat.cast_le.mpr (by unfold unit; omega)
    exact ⟨a,a,_,⟨a,b,rfl⟩,rfl⟩
  change (∑ i ∈ range u.1, c (u.2 i)) ≤ _
  rw [g.sum,sum_image p.numbered.injOn]
  simp [units,c]

end NR15.Root.DNS.Layers
