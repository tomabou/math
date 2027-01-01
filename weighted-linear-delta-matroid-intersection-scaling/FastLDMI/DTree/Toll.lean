import FastLDMI.DTree.Ticket

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V} {o : W}
    {J : Stream.Jobs V K k} {σ : V ≃ Fin m} {z : Route.Locus policy J}
    {x : Traverse.State V K} {D L : Finset V} {α : Fin k} {t : ℕ}

/-! # Pooling the root and all of its disjoint subcalls -/

def allowance (M n j p e : ℕ) :=
  (potential n + n + 1) * stipend M n (j+p) + (n*n+e)*2000

theorem allowance_mono {M n j p e j' p' e' : ℕ}
    (a : j ≤ j') (b : p ≤ p') (c : e ≤ e') :
    allowance M n j p e ≤ allowance M n j' p' e' := by
  unfold allowance stipend
  gcongr

omit [DecidableEq I] in
private theorem merged_bound {M n a b j y p e u : ℕ}
    (d : a + 2*b ≤ potential n) (s : y ≤ p) (h : k ≤ n)
    (r : u ≤ a * stipend M n (j+p) + (n*k+e)*2000) :
    u + (b+1) * stipend M n (j+y) + 1000*0 ≤ allowance M n j p e := by
  unfold allowance
  rw [Nat.mul_zero,add_zero]
  refine (Nat.add_le_add r
    (Nat.mul_le_mul (le_refl (b+1)) (stipend_mono le_rfl (Nat.add_le_add_left s _)))).trans ?_
  rw [add_right_comm,← add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by gcongr)

variable {u : Registry g} {M : ℕ} {U : ℝ} {c : Replies g K} {b : Answer V K}

omit [Field K] in
theorem allowance_ok (a : Registry.Active J k id u) (h : V) (q : k ≤ Fintype.card V)
    (e : b.chosen = choices c) {n : ℕ} (l : 1 ≤ U)
    (time : (n:ℝ) ≤ nodeFee U (small g) (Fintype.card V) M (b.chosen.card+u.busy.card) +
        ∑ i, price U M J k id g i (c i)) :
    ((n + extras (small g) (Fintype.card V) 0:ℕ):ℝ) ≤
      U * (allowance M (Fintype.card V) b.chosen.card (portion volume J k id)
        (portion area J k id):ℝ) := by
  rw [e] at time ⊢
  exact paid l time (merged_bound (potential_split g h) a.size q
    (reserve_split J k id c))

end Root

end
end FastLDMI.DTree
