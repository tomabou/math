import FastLDMI.Blocking.Descent

/-! A ledger for the entries visited in a consecutive interval of grades. -/

namespace FastLDMI.Blocking.Layers
open LDMI Finset Forest

variable {U K : Type} [Field K] {R : Records U K} {o : U} {h : ℕ}

def countAt [Fintype U] (T : Columns U U) (g : U → ℤ) (t : ℤ) :=
  ∑ i, if g i = t then (T i).1 else 0

def window [Fintype U] (T : Columns U U) (g : U → ℤ) (b : ℤ) (k : ℕ) :=
  ∑ i, if b < g i ∧ g i ≤ b+(k:ℤ) then (T i).1 else 0

variable [Fintype U]

@[simp] theorem window_zero (T : Columns U U) (g : U → ℤ) (b : ℤ) :
    window T g b 0 = 0 := by
  unfold window
  apply sum_eq_zero
  intro i _
  rw [if_neg (by omega)]

theorem window_le (T : Columns U U) (g : U → ℤ) (b : ℤ) (k : ℕ) :
    window T g b k ≤ mass T := by
  apply sum_le_sum
  intro i _
  split <;> omega

theorem window_succ (T : Columns U U) (g : U → ℤ) (b : ℤ) (k : ℕ) :
    window T g b (k+1) = window T g b k + countAt T g (b+(k:ℤ)+1) := by
  unfold window countAt
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem countAt_le (T : Columns U U) (g : U → ℤ) (b : ℤ) : countAt T g b ≤ mass T := by
  apply sum_le_sum
  intro i _
  split <;> omega

theorem mass_permute (a : Plane R o h) (T : Columns U U) : mass (T ∘ R.m) = mass T :=
  Equiv.sum_comp (Function.Involutive.toPerm R.m a.invol) (fun i => (T i).1)

def reflected (R : Records U K) (x : U) := R.D - R.g x

theorem countAt_mate (a : Plane R o h) (T : Columns U U) (g : U → ℤ) (b : ℤ) :
    countAt (T ∘ R.m) (g ∘ R.m) b = countAt T g b :=
  Equiv.sum_comp (Function.Involutive.toPerm R.m a.invol) (fun i => if g i = b then (T i).1 else 0)

variable {n : ℕ} {S : Records (Fin n) K} {T : Cols n}

theorem incident (e : Listed S.A T) : Incident S T := by
  intro i x
  exact ⟨fun u => S.alt.flip ((e.mem i x).mp u).2,fun u => (e.mem i x).mpr ⟨trivial,S.alt.flip u⟩⟩

end FastLDMI.Blocking.Layers
