import NR15.SweepScan.Drive

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def cells (K : Mem Bool) (n : ℕ) := #((range n).filter fun i => K i)

theorem cells_count (r : Mem Bool) (n : ℕ) : (enumerate r n).1 = cells r n := by
  have e := enumerate_spec r n
  unfold cells
  rw [← card_range (enumerate r n).1]
  exact card_bij (fun i _ => (enumerate r n).2 i)
    (fun i u => mem_filter.mpr ⟨mem_range.mpr (e.valid i (mem_range.mp u)).1,
      (e.valid i (mem_range.mp u)).2⟩)
    (fun _ f _ g q => e.inject _ (mem_range.mp f) _ (mem_range.mp g) q)
    (fun j y => by
      obtain ⟨i,b,f⟩ := e.all j (mem_range.mp (mem_filter.mp y).1) (mem_filter.mp y).2
      exact ⟨i,mem_range.mpr b,f⟩)

theorem at_zero (r : Mem Bool) (n : ℕ) : widthLeft r n 0 = cells r n := by
  simp [widthLeft,cells]

theorem cells_le (r : Mem Bool) (n : ℕ) : cells r n ≤ n :=
  (card_filter_le ..).trans_eq (card_range n)

def effort (n m : ℕ) (K : Mem Bool) :=
  (n+1)*(cells K m+1)+(m+1)*(cells K n+1)

def ticket (x : Front.Data F) (σ : Mem ℕ) := 40*effort x.1.1 x.1.2 (keep x σ)

theorem allocation (g : Fit x h σ) (i : ℕ) :
    let K := keep x σ
    amount x h σ i ≤
      (if i < x.1.2 then cells K x.1.1 else 0) +
      (if K i then x.1.2 else 0) +
      (if i < x.1.2 ∧ K i then x.1.1 else 0) + cells K x.1.2 + 1 := by
  dsimp only
  rw [amount,Scan.span,batch,cells_count]
  by_cases q : x.2.1 i = h
  · rw [show Scan.take x h σ i = keep x σ by funext j; simp [Scan.take,q]]
    unfold Front.width
    split_ifs <;> omega
  have a : keep x σ i = true := by
    cases b : keep x σ i
    · exact (q (g.skip i b)).elim
    · rfl
  simp only [a,↓reduceIte,and_true]
  apply le_trans (Nat.add_le_add_right (cells_le ..) _)
  unfold Front.width
  split_ifs <;> omega


end NR15.Rake
