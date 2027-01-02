import NR15.Flag.DyadClock

/-! A time prefix is the union of the dyads already fired at
each width, with no duplicated charges. Active copies may have
missing additions inside the unique unfinished interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h q : ℕ} {P : ℕ → Prop}
    {e : Bool} {ι : Type*} {T : ι → ℝ}

variable {A : Type*} [AddCommMonoid A]

theorem jobs (d : 0 < w) (u : q ≤ n) (f : ℕ → A) :
    (∑ a ∈ range q, if fires n e w a then f (job n e w a) else 0) =
      ∑ k ∈ range (n/w), if stamp n e w k < q then f k else 0 := by
  rw [← sum_filter,← sum_filter]
  apply sum_bij (fun a _ => job n e w a)
  · intro a b
    obtain ⟨h,c⟩ := mem_filter.mp b
    have p := mem_range.mp h
    have v := complete c
    rw [← Nat.mul_succ,mul_comm] at v
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_div_iff_mul_le d).mpr v),
      by rw [end_time (p.trans_le u) c]; exact p⟩
  · intro a z b y p
    obtain ⟨r,s⟩ := mem_filter.mp z
    obtain ⟨t,v⟩ := mem_filter.mp y
    exact (end_time ((mem_range.mp r).trans_le u) s).symm.trans
      ((congrArg (stamp n e w) p).trans (end_time ((mem_range.mp t).trans_le u) v))
  · intro k b
    obtain ⟨h,c⟩ := mem_filter.mp b
    have p := Journal.at_width d (mem_range.mp h)
    exact ⟨stamp n e w k,mem_filter.mpr ⟨mem_range.mpr c,due d p⟩,marked d p⟩
  exact fun _ _ => rfl

theorem whole (d : 0 < w) (f : ℕ → A) :
    (∑ a ∈ range n, if fires n e w a then f (job n e w a) else 0) =
      ∑ k ∈ range (n/w), f k := by
  rw [jobs d le_rfl]
  exact sum_congr rfl (fun k h => ite_eq_left (stamped d (Journal.at_width d (mem_range.mp h))))

end NR15.Flag.Dyad
