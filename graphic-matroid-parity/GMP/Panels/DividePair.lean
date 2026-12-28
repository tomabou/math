import GMP.Panels.DivideCount

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

open UMP.Shell.Chain

variable {R : Type} [DecidableEq R] [Fintype R] {M : Matrix (V I R) (V I R) Bit}
  {U : Finset (V I R)}

def mate : V I R → V I R
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inl i
  | .inr (.inr r) => .inr (.inr r)

def steps (U : Finset (V I R)) : Finset I := univ.filter fun i => inl i ∈ U
def roots (U : Finset (V I R)) : Finset R := univ.filter fun r => inr (inr r) ∈ U

omit [Fintype R] in
theorem step_iff {i : I} : i ∈ steps U ↔ inl i ∈ U := by simp [steps]

omit [Fintype I] in
theorem root_iff {r : R} : r ∈ roots U ↔ inr (inr r) ∈ U := by simp [roots]

omit [Fintype I] in
theorem fixed_eq (U : Finset (V I R)) :
    U.filter (fun x => mate x = x) = (roots U).image (fun r => inr (inr r)) := by
  ext x
  rw [mem_filter]
  rcases x with i|(i|r) <;> simp [mate,root_iff]

omit [Fintype I] in
theorem fixed (U : Finset (V I R)) :
    (U.filter (fun x => mate x = x)).card = (roots U).card := by
  rw [fixed_eq,card_image_of_injective]
  exact fun _ _ e => inr.inj (inr.inj e)

theorem fixed_univ :
    ((univ : Finset (V I R)).filter (fun x => mate x = x)).card = Fintype.card R := by
  rw [fixed]
  simp [roots]

theorem divisible {k : ℕ} (L : V I R → ℕ)
    (sym : ∀ x y, M x y = M y x)
    (grade : ∀ x y, M x y ≠ 0 → L x + L y = 2*k+1)
    (pair : ∀ i, L (inl i) + L (inr (inl i)) = 2*k+2)
    (root : ∀ z, L (inr (inr z)) = 0)
    (regular : M.det ≠ 0) : Divisible M mate (fun x => L x % 2 = 0) := by
  refine ⟨regular,sym,fun x y nz => ?_,?_,?_,?_⟩
  · have := grade x y nz
    omega
  · rintro (i|i|z) <;> rfl
  · rintro (i|i|z)
    · rw [mate]
      have := pair i
      omega
    · rw [mate]
      have := pair i
      omega
    rfl
  rintro (i|i|z) e
  · cases e
  · cases e
  rw [root]

end GMP.Panels.Subdivision
