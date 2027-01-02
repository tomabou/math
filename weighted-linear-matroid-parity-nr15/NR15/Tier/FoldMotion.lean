import NR15.Tier.FoldAction
/-! The masked operations simulate all full stamp intervals.
The value at the beginning of each interval is available on its body. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

structure Moves (p : Level.Sound n x) (C : Square F n)
    (Y : ℕ → Fin n → Fin n → F) : Prop where
  init : ∀ i j, ink x i → ¬ink x j → Y 0 i j = C i j
  step : ∀ (q : Slot x) i j, ink x i → ¬ink x j →
    Y (time q + 1) i j =
      if i ∈ Core p q ∧ j ∈ Core p q then action p q (bot q+1) (Y (time q)) i j
      else Y (time q) i j

variable {Y : ℕ → Fin n → Fin n → F}

namespace Moves
variable (v : Moves p C Y)
include v

theorem unchanged (e : ink x i) (f : ¬ink x j)
    (a : d ≤ k) (b : k ≤ (Level.directory x).1)
    (l : ∀ r : Slot x, d ≤ time r → time r < k → i ∈ Core p r → j ∉ Core p r) :
    Y k i j = Y d i j := by
  induction k, a using Nat.le_induction with
  | base => rfl
  | succ k u ih =>
    obtain ⟨r,t⟩ := covers x k b
    have h := v.step r i j e f
    rw [ite_eq_right (fun y => l r (u.trans_eq t.symm) (t.trans_lt (lt_add_one k)) y.1 y.2),t] at h
    exact h.trans (ih (Nat.le_of_succ_le b)
      (fun s y z => l s y (lt_trans z (lt_add_one _))))

theorem begin_at (h : Physical x C) (g : Sums n x)
    (q : Slot x) (i j : Fin n) (u : i ∈ Body p q) (w : j ∈ Body p q)
    (e : ink x i) (f : ¬ink x j) :
    Y (time q) i j = trace x C (top q) i j := by
  induction q using (InvImage.wf top Nat.lt_wfRel.wf).induction generalizing i j with
  | h q ih =>
    by_cases a : top q = 0
    · have t : Y (time q) i j = Y 0 i j := by
        apply v.unchanged e f (Nat.zero_le _) (time_bound q).le
        intro r y b m _
        have := (overlap (shrink p r m) u b).1
        omega
      rw [t,v.init _ _ e f,a]
      rfl
    obtain ⟨r,k⟩ := parent_of p (Nat.pos_of_ne_zero a)
    have d : top r < top q := (depth p r).trans_lt (by rw [k.1];omega)
    have m : Y (time q) i j = Y (time r+1) i j := by
      apply v.unchanged e f (child_before k) (time_bound q).le
      exact fun s l t y _ => child_gap k u l t (shrink p s y)
    have z (a b : Fin n) (x₀ : a ∈ Body p r) (y : b ∈ Body p r) (c : ink x a) (t : ¬ ink x b) :
        Y (time r) a b = trace x C (top r) a b := ih r d a b x₀ y c t
    have l : bot r < Level.depth x i.val := k.1.symm.trans_le (in_body.mp u).1
    have c : bot r < Level.depth x j.val := k.1.symm.trans_le (in_body.mp w).1
    rw [m,v.step _ _ _ e f,ite_eq_left (And.intro (k.2 u) (k.2 w)),k.1]
    exact (action_eq _ _ (k.sub u) (k.sub w) e f z).trans
      (action_trace p h g e f (depth p r) le_rfl (in_core.mp (k.2 u))
        (in_core.mp (k.2 w)) l c)

end Moves
end Wave
end NR15.Tier.Fold
