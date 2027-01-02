import NR15.Avenue.Cross

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}

variable {S U V : Set ℕ} {z z' : ℕ → Option ℤ} {Z : Finset ℕ} {off : ℕ → ℤ}


def Uses (κ : Archive F (Fin n)) (X : List (Fin n)) (S : Set ℕ)
    (z : ℕ → Option ℤ) :=
  ∀ k, z k ≠ none → k ∈ S ∧ ∃ i ∈ X, κ.zone k i

def score (κ : Archive F (Fin n)) (z : ℕ → Option ℤ) :=
  ∑ k ∈ range κ.count, Height.tally κ z k

theorem idle (κ : Archive F (Fin n)) : score κ (fun _ => none) = 0 :=
  sum_eq_zero (fun _ _ => Height.idle _ rfl)

theorem maximum (κ : Archive F (Fin n)) (X : List (Fin n)) (S : Set ℕ) :
    ∃ z, Uses κ X S z ∧ ∀ z', Uses κ X S z' → score κ z' ≤ score κ z := by
  have h (z) : score κ z ≤ κ.count := by
    refine le_trans (b:=∑ _ ∈ range κ.count, (1:ℤ)) (sum_le_sum ?_) (by simp)
    intro k _
    rw [Height.tally]
    exact (sub_le_self _ (by split <;> simp)).trans (Height.meet_bound ..).2
  obtain ⟨u,⟨z,b,rfl⟩,v⟩ := Int.exists_greatest_of_bdd
    (P:=fun u => ∃ z, Uses κ X S z ∧ score κ z = u)
    ⟨κ.count,fun _ ⟨z,_,h₀⟩ => h₀ ▸ h z⟩
    ⟨_,(fun _ => none),fun _ h => (h rfl).elim,rfl⟩
  exact ⟨z,b,fun z' e => v _ ⟨z',e,rfl⟩⟩

def cash (κ : Archive F (Fin n)) (X : List (Fin n)) (S : Set ℕ) :=
  (score κ (maximum κ X S).choose).toNat

theorem available (κ : Archive F (Fin n)) (X : List (Fin n)) (S : Set ℕ) :
    ∃ z, Uses κ X S z ∧ score κ z = cash κ X S := by
  obtain ⟨y,g⟩ := (maximum κ X S).choose_spec
  have h := g (fun _ => none) (fun _ e => (e rfl).elim)
  rw [idle] at h
  exact ⟨_,y,(Int.toNat_of_nonneg h).symm⟩

theorem Uses.le (q : Uses κ X S z) : score κ z ≤ cash κ X S := by
  have y := (maximum κ X S).choose_spec.2 z q
  unfold cash;omega

theorem grow (κ : Archive F (Fin n)) (X : List (Fin n)) (t : S ⊆ U) :
    cash κ X S ≤ cash κ X U := by
  obtain ⟨z,q,h⟩ := available κ X S
  have y : Uses κ X U z := fun i e => ⟨t (q i e).1,(q i e).2⟩
  have := y.le;omega

theorem total {W : ℤ} (q : Height.Limited κ α X W) (S : Set ℕ) :
    (cash κ X S : ℤ) ≤ W := by
  obtain ⟨z,y,h⟩ := available κ X S
  rw [← h]
  exact q z (fun k _ _ t => (y k t).2)


end NR15.Avenue
