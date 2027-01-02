import NR15.Flag.JournalCost

/-! The branching test is constant-time, even if no work is done.
Each loop carries the current dyadic width as a register. -/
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
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}

variable {a : ι → TickIn F} {N R C : ι → ℕ} {M : ι → ℕ → ℕ}

theorem paid_tick (d : 0 < δ) (u : ∀ i, Permit (a i).1.1 (N i) (R i) (C i) (M i))
    (w : ∀ i, 0 < (a i).2.1) :
    Paid F a (tick ∘ a)
      (fun i => price δ (a i).1.1 (N i) (R i) (C i) (M i) (a i).1.2.1 (a i).1.2.2 (a i).2.1) := by
  let T := fun i => price δ (a i).1.1 (N i) (R i) (C i) (M i) (a i).1.2.1 (a i).1.2.2 (a i).2.1
  have b : Budget T := fun i => price_one (w i)
  have f := (show Fixed F (dueAt (F:=F)) by circuit).paid a b
  apply Paid.pair ((show Fixed F (fun z : TickIn F => 2*z.2.1) by circuit).paid a b)
  apply Paid.split b f
  · let J := {i // dueAt (a i) = true}
    have p := billed (a:=fun j : J => work (a j)) d
      (N:=fun j => N j) (R:=fun j => R j) (C:=fun j => C j) (M:=fun j => M j)
      (fun j => u j) (fun j => w j) (fun j => complete j.property)
    have h := (show Fixed F (work (F:=F)) by circuit).paid (fun i : J => a i)
      (fun j => b j)
    apply (h.seq (p.mono ?_)).congr (fun j => (ite_eq_left j.property).symm)
    intro j
    unfold T price
    rw [ite_eq_left (show fires _ _ _ _ from j.property)]
    exact le_add_of_nonneg_left zero_le_one
  exact Paid.input.snd.snd.congr (fun i => (ite_eq_right i.property).symm)

end NR15.Flag.Journal
