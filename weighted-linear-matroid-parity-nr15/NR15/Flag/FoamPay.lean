import NR15.Flag.Foam
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Foam
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Root.DNS Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {ξ : Mem ℕ}
    {D : Finset (Fin N)} {A : Ids} {d : Bool}
    {ι : Type} {T : ι → ℝ}

variable {Y : Type} {u : ι → Y} {a : Y → Ids} {P : Y × ℕ → Bool}
    (g : Budget T) (r₀ : ∀ i, ((a (u i)).1:ℝ) ≤ T i)
include g r₀

theorem paid_pick (b : Fixed F a) (e : Fixed F P) :
    Paid F u (fun i => pick (fun j => P (u i,j)) (a (u i))) T :=
  (Stack.paid_take u b e g r₀).seq
    (Mix.unique_paid g fun i => (Nat.cast_le.mpr (Stack.take_len _ _ _)).trans (r₀ i))

theorem paid_rows {r : Y → ℕ} (b : Fixed F a) (e : Fixed F r) :
    Paid F u (fun i => rows (r (u i)) (a (u i))) T :=
  (b.paid u g).pair (paid_pick g r₀ b
    (P:=fun w => decide (w.2 < r w.1)) (by
      exact Fixed.var.snd.lt (Fixed.var.fst.seq e)))

theorem paid_seats {r : Y → ℕ} {ξ : Y → Mem ℕ}
    (b : Fixed F a) (e : Fixed F r) (m : Fixed F ξ) :
    Paid F u (fun i => seats (ξ (u i)) (r (u i)) (a (u i))) T := by
  exact ((m.paid u g).pair (paid_rows g r₀ b e)).seq
    (Mix.paid_rekey (M:=ξ ∘ u) (C:=fun i => rows (r (u i)) (a (u i))) g fun i c => by
      apply le_trans _ (r₀ i)
      apply Nat.cast_le.mpr
      cases c
      · exact le_rfl
      exact pick_len _ _)

end NR15.Flag.Aux.Foam
