import NR15.Exception.GuessSample

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}




variable {J : Type} {z : ι → J} {v₀ : ι → Mem ℕ}

abbrev Score := (ℕ × ℕ) × (ℕ × ℕ) × Directory

theorem pay_passes (b : Budget S) (u : ∀ i, (s₀ i:ℝ) ≤ S i)
    (pb : Paid F z b₀ S) (pk : Paid F z k₀ S) (pr : Paid F z r₀ S)
    (ps : Paid F z s₀ S) (pv : Paid F z v₀ S) (pd : Paid F z D₀ S) :
    Paid F z (fun i => passes (b₀ i) (k₀ i) (r₀ i) (s₀ i) (v₀ i) (D₀ i)) S := by
  have w := Fixed.var (F:=F) (X:=ℕ × Mem ℕ × Directory)
  let a i := (s₀ i,v₀ i,D₀ i)
  have h : Fixed F (fun v : (ℕ × Mem ℕ × Directory) × ℕ =>
      if mask v.1.2.2 v.2 then 0 else v.1.2.1 v.2) := by unfold mask;circuit
  have c : Paid F z (fun i => labor (s₀ i) (v₀ i) (D₀ i)) S := by
    refine ((ps.pair (pv.pair pd)).seq (w.fst.sumN h a b u)).congr ?_
    intro i
    unfold totalN labor
    exact Fin.sum_univ_eq_sum_range (fun j => if mask (D₀ i) j then 0 else v₀ i j) _
  have y : Fixed F (fun x : Score × ℕ =>
      (decide (x.1.1.1 < x.1.1.2^8) || decide (count x.1.2.2 ≤ 4000*x.1.1.2^3)) &&
        decide (x.2 ≤ 8*(x.1.2.1.1+x.1.2.1.2)*x.1.1.2)) := by
    simp only [pow_succ,pow_zero,one_mul,count]
    circuit
  exact (((pb.pair pk).pair ((pr.pair ps).pair pd)).pair c).thenFixed y b

theorem paid_attempt (A : ι → Grid F) (D : ι → Directory) (b₀ k₀ r₀ s₀ : ι → ℕ) :
    Paid F (fun i => (((b₀ i,k₀ i),(r₀ i,s₀ i),A i),D i))
      (fun i => attempt (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A i) (D i))
      (fun i => (work (r₀ i) (s₀ i):ℝ)) := by
  let W := fun i => (work (r₀ i) (s₀ i):ℝ)
  let J := fun i => (((b₀ i,k₀ i),(r₀ i,s₀ i),A i),D i)
  have b : Budget W := fun i => Nat.one_le_cast.mpr (work_pos ..)
  have u i : (s₀ i:ℝ) ≤ W i := (rect_cost le_rfl).2.1
  have h := Paid.input (F:=F) (a:=J) (T:=W)
  have v := h.fst.snd.seq (pay_sample r₀ s₀ A)
  have j := h.fst.fst
  have g := h.fst.snd.fst
  have y := pay_pick b u j.fst j.snd g.fst g.snd v
  have z := pay_passes b u j.fst j.snd g.fst g.snd v y
  exact Paid.choose (b:=fun i => chosen (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A i)) (d:=D) b z (y.pull Subtype.val) (h.snd.pull Subtype.val)


end NR15.Exception.Kernel
