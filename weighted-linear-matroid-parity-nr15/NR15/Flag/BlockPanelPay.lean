import NR15.Flag.BlockPanel

/-! The flat input entails four sparse rectangular copies, including
both orientations of every nonzero contact. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open DNS.Spine
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type*} {T : ι → ℝ}

namespace Panel
variable {a : ι → Panel F}
    (t : Budget T) (u : ∀ i, ((all (a i)).1:ℝ) ≤ T i)

include t u in
theorem pay_cut : Paid F a (cut ∘ a) T := by
  have v : Fixed F (all (F:=F)) := by circuit
  have b := Stack.paid_take a v
    (show Fixed F (fun z : Panel F × ℕ => ink z.1 z.2) by circuit) t u
  have s := Stack.paid_take a v
    (show Fixed F (fun z : Panel F × ℕ => side z.1 z.2) by circuit) t u
  have e := Stack.paid_take a v
    (show Fixed F (fun z : Panel F × ℕ => ink z.1 z.2 && side z.1 z.2) by circuit) t u
  exact Paid.input.pair (b.pair (s.pair e))

include t u in
theorem pay_entry : Paid F a (entry ∘ a) T :=
  Stack.pay_spread
    (show Fixed F (fun z : Panel F × ℕ => value z.1 z.2) by circuit)
    (show Fixed F (all (F:=F)) by circuit)
    (show Fixed F (fun _ : Panel F => fun _ : ℕ => (0:F)) by circuit) t u

include t u in
theorem pay_read {m : Panel F → Grid F} (p : Paid F a (m ∘ a) T)
    {l r : Cut F → Stack} (fl : Fixed F l) (fr : Fixed F r)
    (w : ∀ i, ((l (cut (a i))).1:ℝ) * ((r (cut (a i))).1 + 1) ≤ T i) :
    Paid F a (fun i => read (a i) (m (a i)) (l (cut (a i))) (r (cut (a i)))) T :=
  ((pay_cut t u).pair p).seq (pay_block (Fixed.var.fst.seq fl)
    (Fixed.var.fst.seq fr) Fixed.var.snd
    (show Fixed F (fun z : ((Cut F × Grid F) × ℕ) × ℕ => use z.1.1.1.1 z.1.2 z.2)
      by circuit) t w)

def charge (x : Panel F) : ℝ :=
  ((all x).1 + 1:ℝ) * ((extra x).1 + 1) + ((black x).1 + 1:ℝ) * ((aside x).1 + 1)

theorem floor (x : Panel F) : (all x).1 + (1:ℝ) ≤ charge x := by
  unfold charge
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity) (by simp)) (by positivity)

theorem pay_code (h : ∀ i, charge (a i) ≤ T i) : Paid F a (code ∘ a) T := by
  have v := fun i => (floor _).trans (h i)
  have t : Budget T := fun i => (show 1 ≤ (_:ℝ) + 1 by simp).trans (v i)
  have u := fun i => (le_add_of_nonneg_right zero_le_one).trans (v i)
  have v₀ : Paid F a ((fun _ : Panel F => fun _ _ : ℕ => (0:F)) ∘ a) T :=
    (show Fixed F (fun _ : Panel F => fun _ _ : ℕ => (0:F)) by circuit).paid a t
  have l : Fixed F (fun z : Cut F => all z.1) := by circuit
  have e : Fixed F (fun z : Cut F => z.2.2.2) := by circuit
  have b : Fixed F (fun z : Cut F => z.2.1) := by circuit
  have s : Fixed F (fun z : Cut F => z.2.2.1) := by circuit
  have q₁ : Paid F a (slice₁ ∘ a) T := pay_read t u v₀ l e (by
    intro i; refine le_trans ?_ (h i); unfold charge cut
    exact le_add_of_le_of_nonneg (by dsimp; gcongr; simp) (by positivity))
  have q₂ : Paid F a (slice₂ ∘ a) T := pay_read t u q₁ e l (by
    intro i; refine le_trans ?_ (h i); unfold charge cut
    exact le_add_of_le_of_nonneg (by dsimp; rw [mul_comm]; gcongr; simp) (by positivity))
  have q₃ : Paid F a (slice₃ ∘ a) T := pay_read t u q₂ b s (by
    intro i; refine le_trans ?_ (h i); unfold charge cut
    exact le_add_of_nonneg_of_le (by positivity) (by dsimp; gcongr; simp))
  have q₄ : Paid F a (slice₄ ∘ a) T := pay_read t u q₃ s b (by
    intro i; refine le_trans ?_ (h i); unfold charge cut
    exact le_add_of_nonneg_of_le (by positivity) (by dsimp; rw [mul_comm]; gcongr; simp))
  let m := fun z : Panel F × Grid F × Mem F =>
    ((((z.2.1,ink z.1),home z.1,all z.1),z.2.2),rank z.1,wage z.1)
  exact (Paid.input.pair (q₄.pair (pay_entry t u))).thenFixed (show Fixed F m by unfold m; circuit) t

end Panel
end NR15.Flag.Numerical
