import NR15.Flag.WeaveState
/-! Local reversible actions compose with no extra initialization
for intermediate packets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Weave
open NR53 NR15.Run NR15.Flag.Numerical NR15.Flag.Ordered Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Crossing NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)} {X : Mem Bundle.Packet} {z w : Mem ℕ}

variable {S : ℕ → Set ℕ} {R : ℕ → Claim F} {E : Claim F} {Y : Grid F}
    {G H : Mem F}


def rangeOf (S : ℕ → Set ℕ) (o r : ℕ) := {j | ∃ i, o ≤ i ∧ i < r ∧ j ∈ S i}

variable (a : Track d c n X z w)
    (stages : ∀ i, o ≤ i → i < r → Local d X c Y S R l back i)
    (env : ∀ i, o ≤ i → i < r → ∀ G, E G → R i G)
    (fixed : ∀ G H, hold (rangeOf S o r) G H → E G → E H)
    (start : h ≤ o) (stop : r ≤ n)

include a stages fixed stop

theorem preserves (u : o ≤ t) (v : t < r) (p : hold (S t) G H)
    (g : body X c Y S h t r E G) : body X c Y S h t r E H := by
  refine ⟨?_,?_,fixed G H (p.mono (fun _ l => ⟨_,u,v,l⟩)) g.2.2⟩
  · intro i m q
    exact (p.mono (stages t u v).inside).preserve (a.spent (by omega) (by omega)) (g.1 i m q)
  intro i m q
  have y : support (X (i+1)) c \ S i ⊆ fresh X c i := by
    intro j b
    exact ⟨b.1,fun e => b.2 ((stages i (by omega) q).changed ⟨e,b.1⟩)⟩
  exact (p.mono (stages t u v).inside).preserve
    ((a.reserved m (by omega)).mono_right y) (g.2.1 i m q)

include env start
theorem step (u : o ≤ t) (v : t < r) :
    Pass d t 1 c l back (S t) (state X c Y S h t r E) (state X c Y S h (t+1) r E) := by
  have q := (stages _ u v).pass.frame (R:=body X c Y S h t r E)
    (fun _ _ => preserves a stages fixed stop u v)
  have p₀ : state X c Y S h t r E = fun G => src X c Y S t (R t) G ∧ body X c Y S h t r E G :=
    funext fun _ => propext (before v (env _ u v))
  have p₁ : state X c Y S h (t+1) r E =
      fun G => dst X c Y t (R t) G ∧ body X c Y S h t r E G :=
    funext fun _ => propext (after (start.trans u) (env _ u v))
  rw [p₀,p₁]
  exact q

theorem run (k : o+m ≤ r) : Pass d o m c l back (rangeOf S o r)
    (state X c Y S h o r E) (state X c Y S h (o+m) r E) := by
  induction m with
  | zero => exact Pass.empty.enlarge (Set.empty_subset _)
  | succ m ih =>
    have b : o+m < r := k
    exact ((ih b.le).join (step a stages env fixed start stop (Nat.le_add_right ..) b)).enlarge
      (Set.union_subset (Set.Subset.refl _) (fun _ u => ⟨_,Nat.le_add_right ..,b,u⟩))

end NR15.Flag.Aux.Weave

