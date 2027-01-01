import FastLDMI.Tier.Track.Local

/-!
# Total number of eligible coefficients in the marked small components

For each marked axis, its cell may grow by at most M before further
growth no longer needs to be counted. All cells of size at least M
are outside this charge. The factor 4 on the initial number of axes
permits arbitrary starting groups.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

variable {c x y d : ℤ} {M : ℕ} {C S₀ : Finset V} {m m' : V → V} {w : V → ℤ}

def funds (D : Finset V) (w : V → ℤ) (M : ℕ) (m : V → V) (q : V → ℤ) :=
  (∑ j, latent D w M m q j) + 10 * (∑ j ∈ D, (M - reserve M m j))

theorem ceiling : funds D w M m q ≤ 4 * Fintype.card V + 10 * (D.card * M) := by
  have u := sum_le_sum (s:=univ) (f:=latent D w M m q) (g:=fun _ => 4)
    (fun _ _ => latent_le)
  have g := sum_le_sum (s:=D) (fun j _ => Nat.sub_le M (reserve M m j))
  rw [sum_const,smul_eq_mul,card_univ,Nat.mul_comm] at u
  rw [sum_const,smul_eq_mul] at g
  exact Nat.add_le_add u (Nat.mul_le_mul_left _ g)

theorem Segment.decrease (b : Segment D w M m m' C h q p l) :
    occur D M C q h l + funds D w M m' p ≤ funds D w M m q := by
  have y : (∑ j ∈ D, gains M m m' j) + (∑ j ∈ D, (M - reserve M m' j)) =
      ∑ j ∈ D, (M - reserve M m j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have g := b.reserve_le M j
    have h : reserve M m' j ≤ M := min_le_left _ _
    unfold gains
    omega
  have z := b.mixed
  unfold funds
  omega

theorem telescope {n : ℕ} {r : ℕ → ℕ} {t : Fin n → ℕ}
    (a : ∀ i, t i + r (i.val+1) ≤ r i.val) :
    (∑ i, t i) + r n ≤ r 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (t:=t ∘ Fin.castSucc) (fun i => a _)
    have g : t (Fin.last n) + r (n+1) ≤ r n := a _
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left g _).trans h

theorem spent {n : ℕ} {ms : ℕ → V → V} {qs : ℕ → V → ℤ}
    {S : Fin n → Finset V} {a : Fin n → V} {t : Fin n → ℤ}
    (b : ∀ i : Fin n, Segment D w M (ms i) (ms (i.val+1)) (S i) (a i)
      (qs i) (qs (i.val+1)) (t i)) :
    (∑ i : Fin n, occur D M (S i) (qs i) (a i) (t i)) ≤
      4 * Fintype.card V + 10 * (D.card * M) := by
  have h := telescope (n:=n) (r:=fun j => funds D w M (ms j) (qs j))
    (t:=fun i => occur D M (S i) (qs i) (a i) (t i)) (fun i => (b i).decrease)
  exact (Nat.le_add_right ..).trans (h.trans ceiling)


end
end FastLDMI.Tier.Track
