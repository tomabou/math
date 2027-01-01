import FastLDMI.Audit.History.Path

/-! # A scalar history of exposed ordinary prices

Only a one-sided bound on the visible prices of ordinary pairs is
needed. In particular no bound on hidden branches is assumed. All
suprema and sums here are proof quantities.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Unroll Arbor Harvest Numeric
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} {X : Store (Axes T I) K}
  {x y : Stripe (Axes T I) K} {L M : Mat (Axes T I) K}
  {t : Event (Axes T I) K}

def debt (X : Store (Axes T I) K) : ℕ :=
  univ.sup fun i : I ⊕ I => (-X.q (inr i)).toNat

def budget (m F R : ℕ) := m * (F+R)

omit [DecidableEq T] [DecidableEq I] [Fintype T] [Field K] in
theorem floor (X : Store (Axes T I) K) (i : I ⊕ I) :
    -(debt X : ℤ) ≤ X.q (inr i) := by
  have h : (-X.q (inr i)).toNat ≤ debt X :=
    le_sup (f:=fun i : I ⊕ I => (-X.q (inr i)).toNat) (mem_univ i)
  omega

variable [DecidableEq W] (d : Slot W k) (w : Unroll.Path (plant S) U s)
    (C : Mat (Axes W I) K) (top : w.x k = stripe X)
    {F : ℕ} (fee : ∀ i, S.fee i ≤ (F : ℤ))

include top d C in
theorem deficit :
    2 * (future s 0 : ℤ) ≤ ∑ i : I, (2*S.fee i - pairSum X.q i) := by
  have b := cost w 0 (Nat.zero_le k)
  have bot (i : I) : pairSum (w.x 0).q i = 2*S.fee i := payment d w C i
  simp only [top,stripe,bot] at b
  rw [sum_sub_distrib]
  omega

include top d C fee in
theorem total :
    future s 0 ≤ budget (Fintype.card I) F (debt X) := by
  have b := deficit d w C top
  have u (i : I) : 2*S.fee i - pairSum X.q i ≤ 2 * ((F : ℤ) + debt X) := by
    have f := floor X (inl i)
    have g := floor X (inr i)
    have z := fee i
    unfold pairSum
    omega
  have a := b.trans (sum_le_sum (fun i _ => u i))
  rw [sum_const,card_univ,nsmul_eq_mul] at a
  have e : ((Fintype.card I : ℤ) * (2 * ((F : ℤ) + debt X))) =
      2 * (budget (Fintype.card I) F (debt X) : ℤ) := by
    simp only [budget,Nat.cast_mul,Nat.cast_add]
    ring
  rw [e] at a
  omega

include top d C fee in
theorem exposed (j : I ⊕ I) :
    |X.q (inr j)| ≤ 2 * (F : ℤ) + debt X := by
  have b (i : I) : pairSum X.q i ≤ 2 * (F : ℤ) := by
    have u := monotone w i k le_rfl
    have bot : pairSum (w.x 0).q i = 2*S.fee i := payment d w C i
    rw [top,bot] at u
    exact u.trans (by have := fee i; omega)
  have f := floor X j
  rcases j with i | i
  · have g := floor X (inr i)
    have u := b i
    unfold pairSum at u
    exact abs_le.mpr (by constructor <;> omega)
  have g := floor X (inl i)
  have u := b i
  unfold pairSum at u
  exact abs_le.mpr (by constructor <;> omega)

include top d C fee in
theorem all_stages (j : I ⊕ I) (n : ℕ) (b : n ≤ k) :
    |(w.x n).q (inr j)| ≤ 2 * (F : ℤ) + debt X + future s 0 := by
  have a := exposed d w C top fee j
  have u := shift w (inr j) n b
  have l := future_le (s:=s) n
  simp only [top,stripe,abs_le] at a u
  exact abs_le.mpr (by constructor <;> omega)

end FastLDMI.Audit.History
