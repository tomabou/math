import GMP.Near.Markers.Ready

/-! # Static construction of the dictionary of windows -/

namespace GMP.Near.Markers

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Trail
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.Commit

open GMP.Structures.Generation (Reads)

def params (s : Batch) : Header := (s.2.1.1.size,6*s.2.1.1.size+s.1+1,s.2.2.1)
def paramsCode : Formula Bit params := by fixed_formula

def ready (z : Batch × Records) : Run (Batch × Source) :=
  Cost.bind (paramsCode.run z.1) fun p => ret (z.1,p,z.2)

def mount (s : Batch) :=
  Cost.bind (generate s) fun z => Cost.bind (ready z) (frame sort)

theorem checkedReady : Checked Bit ready := by
  have p : Expr Bit (fun z : Batch × Records => paramsCode.run z.1) :=
    .input (.fst .arg) paramsCode.check
  have r : Move Bit (fun z : (Batch × Records) × Header => (z.1.1,z.2,z.1.2)) :=
    by certify_cost
  exact .bind p (.value r)

theorem checkedMount : Checked Bit mount :=
  .pipe checkedGenerate (.pipe checkedReady (.frame checkedSort))

attribute [local irreducible] generate sort

theorem ready_spec : ∃ C : ℕ, ∀ s, let z := generate s
    let src := (params s,z.1.2)
    (mount s).1 = (s,(sort src).1) ∧ Reads z.1.2 s.2.1.1.size (marker s) ∧
      (mount s).2 ≤ C*(1+s.2.2.1)*(s.2.1.1.size+1) + (sort src).2 := by
  obtain ⟨A,gen⟩ := generate_spec
  obtain ⟨B,c⟩ := paramsCode.bounded
  refine ⟨A+(B+3),?_⟩
  intro s
  obtain ⟨eq,r,t⟩ := gen s
  have := c s
  have allowance := Nat.mul_le_mul_left (B+3)
    (show 0 < (1+s.2.2.1)*(s.2.1.1.size+1) by positivity)
  simp only [mount,ready,Cost.bind,Cost.frame,ret,eq,paramsCode.value]
  refine ⟨trivial,r,?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc (B+3)]
  omega

end GMP.Near.Markers

/-! # A uniform construction bound -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Search.Cuts.Family
open GMP.Near.Markers (marker)

namespace Boundary

variable {R : ℕ → Node n m} {u₀ v₀ : Node n m} {w₀ : Near.Radix.Key} {p₀ : h.Peak}
attribute [local irreducible] FrozenChart.charts

open GMP.Near.Markers (Responds)
open GMP.Structures.Generation (Reads)

variable {m₀ : Near.Markers.Table} {A : Near.Markers.Records}


private theorem price {u v w x y cap k : ℕ}
    (a : u ≤ x*(1+w)*(cap+1)+v) (b : v ≤ y*(cap+(6*cap+k+1)+1)) :
    u ≤ (x+7*y)*(1+w)*(cap+k+1) := by
  have one := Nat.mul_le_mul_left (x*(1+w)) (show cap+1 ≤ cap+k+1 by omega)
  have two := Nat.mul_le_mul_left y (show cap+(6*cap+k+1)+1 ≤ 7*(cap+k+1) by omega)
  have three := Nat.mul_le_mul_right (cap+k+1)
    (Nat.mul_le_mul_left (7*y) (show 1 ≤ 1+w by omega))
  rw [Nat.mul_one] at three
  rw [← Nat.mul_assoc,Nat.mul_comm y 7] at two
  rw [Nat.add_mul,Nat.add_mul]
  exact a.trans (Nat.add_le_add one (b.trans (two.trans three)))

attribute [local irreducible] Near.Markers.mount Near.Markers.sort Near.Markers.generate

theorem params (lib : Trail.Valid h L) : Near.Markers.params (k,L) = header n m k := by
  have size : L.1.1.size = Tree.capacity n m := by rw [lib.source]; exact h.stores.size
  simp only [Near.Markers.params,header,radix,lib.amount,size]

theorem setup : ∃ C : ℕ, ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {L : Library}, Trail.Valid h L →
    let z := Near.Markers.mount (k,L)
    z.1.1 = (k,L) ∧ (∃ R, Prepared h R L z.1.2) ∧
    z.2 ≤ C*(1+Time.width (Tree.capacity n m))*(Tree.capacity n m+k+1) := by
  obtain ⟨A,work⟩ := Near.Markers.ready_spec
  obtain ⟨B,sorted⟩ := Near.Markers.sort_spec
  refine ⟨A+7*B,?_⟩
  intro n m k G s t a h L lib
  obtain ⟨e,r,c⟩ := work (k,L)
  obtain ⟨R,gate⟩ := h.passage lib.lineage
  have size : L.1.1.size = Tree.capacity n m := by rw [lib.source]; exact h.stores.size
  dsimp only at e r c ⊢
  rw [params lib] at e c
  rw [lib.amount,size] at c
  obtain ⟨same,good,pay⟩ := sorted (proper lib gate r)
  rw [e]
  refine ⟨rfl,⟨R,good,congrArg Prod.fst same,?_,lib,gate⟩,price c pay⟩
  intro i hi
  rw [Near.Markers.row,same]
  exact row_eq lib r hi

end Boundary
end GMP.Panels.FrozenChart
