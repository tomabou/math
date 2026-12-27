import WLMI.ColorHeight.Small
import WLMI.Circuits.GenLoop

/-! # Sums and products in setup programs -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {n : C.Aux}

theorem NatG.sum {f : ∀ p, C.D p → ℕ → ℕ} (h : NatG C n) (s : Fits C n)
    (hf : NatG (C.each n) (fun p i => f p i.1 i.2.val)) :
    NatG C (fun p x => ∑ i ∈ range (n p x), f p x i) := by
  let a : C.Trace .nat := fun p x k => ∑ i ∈ range k, f p x i
  refine Gen.linear a h s (((NatG.const 0)).change fun _ _ => by simp [a]) ?_
  refine Advances.gather a .add hf ?_
  intro p i
  simp [Op.eval,a,sum_range_succ]

theorem NatG.sumFin {f : ∀ p x, Fin (n p x) → ℕ} (h : NatG C n) (s : Fits C n)
    (hf : NatG (C.each n) (fun p i => f p i.1 i.2)) :
    NatG C (fun p x => ∑ i, f p x i) := by
  let a := fun p x i => if e : i < n p x then f p x ⟨i,e⟩ else 0
  have ha : NatG (C.each n) (fun p i => a p i.1 i.2.val) :=
    hf.change fun p i => by simp only [a,dite_eq_left i.2.isLt]
  refine (NatG.sum (f:=a) h s ha).change fun p x => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [a,i.isLt]

theorem RlG.sum {f : ∀ p, C.D p → ℕ → ℝ} (h : NatG C n) (s : Fits C n)
    (hf : RlG (C.each n) (fun p i => f p i.1 i.2.val)) :
    RlG C (fun p x => ∑ i ∈ range (n p x), f p x i) := by
  let a : C.Trace .real := fun p x k => ∑ i ∈ range k, f p x i
  refine Gen.loop a h s ((RlG.zero).change fun _ _ => by simp [a]) ?_
  exact (RlG.add (Gen.state n a) (Gen.next hf a)).change fun _ _ => by simp [a,sum_range_succ]

theorem RlG.sumFin {f : ∀ p x, Fin (n p x) → ℝ} (h : NatG C n) (s : Fits C n)
    (hf : RlG (C.each n) (fun p i => f p i.1 i.2)) :
    RlG C (fun p x => ∑ i, f p x i) := by
  let a := fun p x i => if e : i < n p x then f p x ⟨i,e⟩ else 0
  have ha : RlG (C.each n) (fun p i => a p i.1 i.2.val) :=
    hf.change fun p i => by simp only [a,dite_eq_left i.2.isLt]
  refine (RlG.sum (f:=a) h s ha).change fun p x => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [a,i.isLt]

theorem RlG.prod {f : ∀ p, C.D p → ℕ → ℝ} (h : NatG C n) (s : Fits C n)
    (hf : Small (C.each n) (fun p i => f p i.1 i.2.val)) :
    RlG C (fun p x => ∏ i ∈ range (n p x), f p x i) := by
  let a : C.Trace .real := fun p x k => ∏ i ∈ range k, f p x i
  refine Gen.loop a h s ((RlG.one).change fun _ _ => by simp [a]) ?_
  exact (RlG.mul (Gen.state n a) (Small.next hf a)).change fun _ _ => by simp [a,prod_range_succ]

theorem RlG.prodFin {f : ∀ p x, Fin (n p x) → ℝ} (h : NatG C n) (s : Fits C n)
    (hf : Small (C.each n) (fun p i => f p i.1 i.2)) :
    RlG C (fun p x => ∏ i, f p x i) := by
  let a := fun p x i => if e : i < n p x then f p x ⟨i,e⟩ else 1
  have ha : Small (C.each n) (fun p i => a p i.1 i.2.val) :=
    hf.change fun p i => by simp only [a,dite_eq_left i.2.isLt]
  refine (RlG.prod (f:=a) h s ha).change fun p x => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  simp [a,i.isLt]

theorem KG.sum {f : ∀ p, C.D p → ℕ → p.K} (h : NatG C n) (s : Fits C n)
    (hf : KG (C.each n) (fun p i => f p i.1 i.2.val)) :
    KG C (fun p x => ∑ i ∈ range (n p x), f p x i) := by
  let a : C.Trace .field := fun p x k => ∑ i ∈ range k, f p x i
  refine Gen.linear a h s ((KG.zero).change fun _ _ => by simp [a]) ?_
  refine Advances.gather a .kadd hf ?_
  intro p i
  simp [Op.eval,a,sum_range_succ]

theorem KG.sumFin {f : ∀ p x, Fin (n p x) → p.K} (h : NatG C n) (s : Fits C n)
    (hf : KG (C.each n) (fun p i => f p i.1 i.2)) :
    KG C (fun p x => ∑ i, f p x i) := by
  let a := fun p x i => if e : i < n p x then f p x ⟨i,e⟩ else 0
  have ha : KG (C.each n) (fun p i => a p i.1 i.2.val) :=
    hf.change fun p i => by simp only [a,dite_eq_left i.2.isLt]
  refine (KG.sum (f:=a) h s ha).change fun p x => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [a,i.isLt]

theorem KG.prod {f : ∀ p, C.D p → ℕ → p.K} (h : NatG C n) (s : Fits C n)
    (hf : KG (C.each n) (fun p i => f p i.1 i.2.val)) :
    KG C (fun p x => ∏ i ∈ range (n p x), f p x i) := by
  let a : C.Trace .field := fun p x k => ∏ i ∈ range k, f p x i
  refine Gen.linear a h s ((KG.one).change fun _ _ => by simp [a]) ?_
  refine Advances.gather a .kmul hf ?_
  intro p i
  simp [Op.eval,a,prod_range_succ]

theorem KG.prodFin {f : ∀ p x, Fin (n p x) → p.K} (h : NatG C n) (s : Fits C n)
    (hf : KG (C.each n) (fun p i => f p i.1 i.2)) :
    KG C (fun p x => ∏ i, f p x i) := by
  let a := fun p x i => if e : i < n p x then f p x ⟨i,e⟩ else 1
  have ha : KG (C.each n) (fun p i => a p i.1 i.2.val) :=
    hf.change fun p i => by simp only [a,dite_eq_left i.2.isLt]
  refine (KG.prod (f:=a) h s ha).change fun p x => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  simp [a,i.isLt]

end WLMI.Design
