import NR15.Flag.DyadTest

/-! Select the copies from the local order at the beginning of an
interval. The result inherits this same order, including any ties. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h : ℕ} {P : ℕ → Prop}
    {ι : Type*} {T : ι → ℝ}


abbrev Menu := Life × Span × Ids
def flags (z : Menu) := tab false z.2.2.1 (fun j => selected (z.1,z.2.1,z.2.2.2 j))
def positions (z : Menu) := enumerate (flags z) z.2.2.1
def pick (z : Menu) : Ids :=
  ((positions z).1,tab 0 (positions z).1 (z.2.2.2 ∘ (positions z).2))
def active (z : Menu) (i : ℕ) := Chosen (alive z.1 i) z.2.1.1 z.2.1.2

variable {z : Menu}

theorem at_position (u : i < z.2.2.1) : flags z i = true ↔ active z (z.2.2.2 i) := by
  rw [flags,tab_in _ _ u]
  exact selected_iff

theorem traces (u : i < (pick z).1) : (pick z).2 i = z.2.2.2 ((positions z).2 i) :=
  tab_in _ _ u

theorem true_at (u : i < (pick z).1) : (positions z).2 i < z.2.2.1 ∧ active z ((pick z).2 i) := by
  obtain ⟨v,e⟩ := (enumerate_spec (flags z) z.2.2.1).valid i u
  rw [traces u]
  exact ⟨v,(at_position v).mp e⟩

theorem brought (u : i < z.2.2.1) (v : active z (z.2.2.2 i)) :
    ∃ j < (pick z).1, (pick z).2 j = z.2.2.2 i := by
  obtain ⟨j,w,p⟩ := (enumerate_spec _ _).all _ u ((at_position u).mpr v)
  exact ⟨j,w,(traces (z:=z) w).trans (congrArg _ p)⟩

theorem earlier (d : i < j) (u : j < (pick z).1) :
    (positions z).2 i < (positions z).2 j :=
  Postorder.Split.Pages.enum_lt (flags z) z.2.2.1 d u


theorem below (u : i < (pick z).1) : i ≤ (positions z).2 i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (earlier (by omega) u))

theorem size (z : Menu) : (pick z).1 ≤ z.2.2.1 := by
  by_contra! e
  exact Nat.not_lt_of_ge (below e) (true_at e).1

theorem inject (e : Set.InjOn z.2.2.2 (range z.2.2.1)) :
    Set.InjOn (pick z).2 (range (pick z).1) := by
  intro a ha b hb p
  have u := mem_range.mp ha
  have v := mem_range.mp hb
  rw [traces u,traces v] at p
  have q := e (mem_range.mpr (true_at u).1) (mem_range.mpr (true_at v).1) p
  rcases lt_trichotomy a b with r|r|r
  · exact False.elim ((earlier r v).ne q)
  · exact r
  · exact False.elim ((earlier r u).ne q.symm)

end NR15.Flag.Dyad
