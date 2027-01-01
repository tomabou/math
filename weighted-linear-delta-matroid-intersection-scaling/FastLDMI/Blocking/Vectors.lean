import FastLDMI.Blocking.Order

/-!
The rows of a compressed contact table are vectors over the original axes.
The bilinear evaluation below realizes precisely the signed contraction,
including in characteristic two. The vectors are used for specifications,
without an assumption that cofactors are unit operations.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section

variable {U V K : Type} [Field K] [Fintype V] {A : Mat V K}

def contact (A : Mat V K) (v w : V → K) : K := ∑ i, v i * mv A w i

def pull (A : Mat V K) (rows : U → V → K) : Mat U K :=
  fun i j => contact A (rows i) (rows j)

theorem pull_alt (a : Alt A) (rows : U → V → K) : Alt (pull A rows) where
  diag i := a.quad (rows i)
  skew i j := a.orth (rows i) (rows j)

theorem pull_basis [DecidableEq V] (A : Mat V K) :
    pull A basis = A := by
  funext i j
  simp [pull,contact,basis]

theorem contact_zero_left (A : Mat V K) (v : V → K) : contact A 0 v = 0 := by
  simp [contact]

theorem contact_zero_right (A : Mat V K) (v : V → K) : contact A v 0 = 0 := by
  simp [contact,mv]

theorem contact_scalar (A : Mat V K) (r : K) (v w : V → K) :
    contact A (fun i => r * v i) w = r * contact A v w := by
  simp [contact,mul_sum,mul_assoc]

theorem contact_change (A : Mat V K) (v z w : V → K) (r : K) :
    contact A (fun i => v i - r * z i) w = contact A v w - r * contact A z w := by
  simp [contact,mul_sum,sub_mul,sum_sub_distrib,mul_assoc]

def mix (rows : U → V → K) (S : Finset U) (c : U → K) (x : V) : K :=
  ∑ i ∈ S, c i * rows i x

theorem contact_mix (A : Mat V K) (rows : U → V → K) (S : Finset U)
    (c : U → K) (w : V → K) :
    contact A (mix rows S c) w = ∑ i ∈ S, c i * contact A (rows i) w := by
  simp only [contact,mix,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

omit [Fintype V] in
theorem mix_supp {rows : U → V → K} {S : Finset U} {C : Finset V} {c : U → K}
    (h : ∀ i ∈ S, c i ≠ 0 → Supp C (rows i)) : Supp C (mix rows S c) := by
  intro x hx
  refine sum_eq_zero fun i hi => ?_
  by_cases hc : c i = 0
  · rw [hc,zero_mul]
  · rw [h i hi hc x hx,mul_zero]

variable [Fintype U] [DecidableEq U]

def out (A : Mat V K) (rows : U → V → K) (S : Finset U) : V → K :=
  mix rows S (cof (pull A rows) S)

omit [Fintype U] in
theorem pull_update (a : Alt A) (rows : U → V → K) (r : U) (v : V → K) :
    pull A (Function.update rows r v) =
    setRow (pull A rows) r (fun j => contact A v (rows j)) := by
  funext i j
  by_cases hi : i = r
  · subst i
    by_cases hj : j = r
    · subst j
      rw [(pull_alt a _).diag]
      simp [setRow]
    · simp [setRow,pull,hj]
  · by_cases hj : j = r
    · subst j
      simp [setRow,pull,hi]
      exact a.orth _ _
    · simp [setRow,pull,hi,hj]

theorem pull_out (a : Alt A) (rows : U → V → K) (r : U) (S : Finset U) :
    pull A (Function.update rows r (out A rows S)) = contract (pull A rows) S r := by
  rw [pull_update a,contract]
  congr 1
  funext j
  exact contact_mix _ _ _ _ _

def vectors (A : Mat V K) : List (Shell U) → (U → V → K) → Finset U →
    (U → V → K) × Finset U
  | [],rows,S => (rows,S)
  | e::L,rows,S => vectors A L (Function.update rows e.2 (out A rows (S ∩ e.1)))
      (replaceBlock S e.1 e.2)

theorem vectors_shrink (a : Alt A) (L : List (Shell U)) (rows : U → V → K)
    (S : Finset U) : let z := vectors A L rows S
    (pull A z.1,z.2) = shrinkAll L (pull A rows) S := by
  induction L generalizing S rows with
  | nil => rfl
  | cons e L ih =>
    simp only [vectors,shrinkAll]
    exact (ih _ _).trans (by rw [pull_out a])

theorem vectors_regular (a : Alt A) [DecidableEq V] {L : List (Shell V)}
    {S : Finset V} (o : Ordered L) (h : ∀ e ∈ L, Single A S e.1) :
    let z := vectors A L basis S
    Reg A S ↔ Reg (pull A z.1) z.2 := by
  have e := vectors_shrink a L basis S
  simp only [pull_basis] at e
  have p := (shrink_correct o a h).2
  rw [← e] at p
  exact p

end
end FastLDMI.Blocking
