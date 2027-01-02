import NR15.Flag.JournalPermit

/-! A fixed width costs at most two occurrences per persistent
copy. It also uses each recorded side mass only once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical

variable {x : Book F} {r : ℕ} {mass : ℕ → ℕ}

def names (x : Book F) (w k : ℕ) :=
  (range (count x w k)).image (targets (x,w,k)).2

theorem named : i ∈ names x w k → kept x i w k := by
  intro p
  obtain ⟨j,b,rfl⟩ := mem_image.mp p
  exact listed (z:=(x,w,k)) (mem_range.mp b)

theorem copies (u : Permit x n r c mass) (d : 0 < w) {K : Finset ℕ}
    (g : ∀ k ∈ K, w*k+w ≤ depth x) :
    ∑ k ∈ K, count x w k ≤ 2*r := by
  obtain ⟨R,h,f⟩ := u.few
  have e (k : ℕ) (q : k ∈ K) : count x w k = ∑ i ∈ R, if i ∈ names x w k then 1 else 0 := by
    have t : names x w k ⊆ R := fun i p => f _ _ ((named p).1 _ (begins d))
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have p : R.filter (· ∈ names x w k) = names x w k :=
      Finset.ext (fun _ => mem_filter.trans (and_iff_right_of_imp fun a => t a))
    rw [p,names,count,card_image_of_injOn (single u.census (show w*k < depth x by
      have := g k q; omega) rfl),card_range]
  rw [sum_congr rfl e,sum_comm]
  apply le_trans (sum_le_sum (g:=fun _ => 2) ?_)
  · simp; omega
  intro i _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact limited d (u.period i) (fun _ z => named (mem_filter.mp z).2)

theorem mass_sum (mass : ℕ → ℕ) (w a : ℕ) :
    ∑ k ∈ range a, ∑ j ∈ range w, mass (w*k+j) = ∑ t ∈ range (w*a), mass t := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

theorem at_width (d : 0 < w) (g : k < m/w) : w*k+w ≤ m := by
  rw [← Nat.mul_succ,mul_comm]
  exact (Nat.le_div_iff_mul_le d).mp g

end NR15.Flag.Journal
