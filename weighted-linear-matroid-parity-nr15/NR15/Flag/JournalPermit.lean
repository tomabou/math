import NR15.Flag.JournalDue

/-! Charge a single dyadic action. The witnesses may be chosen
independently for each run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

structure Permit (x : Book F) (n r c : ℕ) (mass : ℕ → ℕ) where
  census : Census x
  shape : Shape x n r
  ok : ∀ w k, 0 < w → w*k+w ≤ depth x → wanted (x,w,k) →
    Replay.Valid (input (x,w,k)) n c (∑ t ∈ range w, mass (w*k+t))
  period : ∀ i, Period (live x i)
  few : ∃ R : Finset ℕ, R.card ≤ r ∧ ∀ i t, live x i t → i ∈ R

variable {x : Book F} {r : ℕ} {mass : ℕ → ℕ}
def Permit.build [DecidableEq D] (v : Accounts x S) (u : Census x) (h : Shape x n r)
    (g : ∀ i, Period (live x i))
    (f : ∃ R : Finset ℕ, R.card ≤ r ∧ ∀ i t, live x i t → i ∈ R) :
    Permit x n r S.card v.mass where
  census := u
  shape := h
  ok w k p e b := by
    obtain ⟨d,a⟩ := Bool.and_eq_true_iff.mp b
    exact v.valid u h p e (of_decide_eq_true a) (of_decide_eq_true d)
  period := g
  few := f

def cost (δ : ℝ) (x : Book F) (n r c : ℕ) (mass : ℕ → ℕ) (w k : ℕ) :=
  fee δ x n r c w k (∑ t ∈ range w, mass (w*k+t))

theorem billed {a : ι → Action F} {N R C : ι → ℕ} {M : ι → ℕ → ℕ}
    (d : 0 < δ) (u : ∀ i, Permit (a i).1.1 (N i) (R i) (C i) (M i))
    (q : ∀ i, 0 < (a i).1.2.1)
    (g : ∀ i, (a i).1.2.1 * (a i).1.2.2 + (a i).1.2.1 ≤ depth (a i).1.1) :
    Paid F a (perform ∘ a)
      (fun i => cost δ (a i).1.1 (N i) (R i) (C i) (M i) (a i).1.2.1 (a i).1.2.2) :=
  paid_perform d (fun i => floor (q i))
    (fun i => (basic (u i).shape (q i) (g i)).1)
    (fun i => height (q i))
    (fun i => (basic (u i).shape (q i) (g i)).2)
    (n₀:=N) (m₀:=C) (p₀:=fun i => ∑ t ∈ range (a i).1.2.1, M i ((a i).1.2.1 * (a i).1.2.2+t))
    (fun i => (u i).ok _ _ (q i) (g i))
    (fun i _ => enough d.le (u i).shape (q i) (g i))

end NR15.Flag.Journal
