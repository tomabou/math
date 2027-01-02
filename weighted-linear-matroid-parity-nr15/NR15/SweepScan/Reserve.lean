import NR15.SweepScan.Gates

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def widthLeft (K : Mem Bool) (n i : ℕ) :=
  #((range n).filter fun j => i ≤ j ∧ K j = true)

theorem width_mono (K : Mem Bool) (n : ℕ) (p : i ≤ j) :
    widthLeft K n j ≤ widthLeft K n i :=
  card_le_card (monotone_filter_right _ (fun _ _ u => ⟨p.trans u.1,u.2⟩))

theorem width_strict (q : i < n) (l : K i = true) (w : i < j) :
    widthLeft K n j < widthLeft K n i := by
  refine card_lt_card ⟨monotone_filter_right _ (fun _ _ u => ⟨w.le.trans u.1,u.2⟩),?_⟩
  intro u
  have v := u (mem_filter.mpr ⟨mem_range.mpr q,le_rfl,l⟩)
  exact (Nat.not_le_of_gt w) (mem_filter.mp v).2.1

def amount (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (i : ℕ) :=
  Scan.span x h σ i + 1

def credit (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (a : Desk F) :=
  ∑ i ∈ range x.1.1, if (a.1 i).1 then 0 else amount x h σ i

def tax (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (a : Desk F) (i : ℕ) :=
  if eligible x a i then amount x h σ i else 0

def spent (x : Front.Data F) (r i : ℕ) (a : Desk F) := visit (burn x r i a)

theorem spend (q : i < x.1.1) (a : Desk F) (h r : ℕ) (σ : Mem ℕ) :
    credit x h σ a = tax x h σ a i + credit x h σ (spent x r i a) := by
  by_cases z : eligible x a i = true
  · have p : (a.1 i).1 = false := by
      have v := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp z).1
      simpa using v.1
    have t : (spent x r i a).1 = post x a i := by
      simp only [spent,visit,Front.write,burn,point,z,ite_true,book]
    unfold credit
    rw [tax,ite_eq_left z,t,← add_sum_erase _ _ (mem_range.mpr q),
      ← add_sum_erase (range _) (fun j => if (post x a i j).1 then 0 else amount x h σ j)
        (mem_range.mpr q),p]
    simp only [post,store_same,ite_true,Bool.false_eq_true,ite_false,zero_add]
    apply congrArg (amount x h σ i + ·)
    apply sum_congr rfl
    intro j b
    simp only [store_other _ _ (mem_erase.mp b).1]
  simp [tax,spent,visit,burn,point,z]


end NR15.Rake
