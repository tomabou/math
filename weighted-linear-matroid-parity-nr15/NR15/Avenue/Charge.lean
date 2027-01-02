import NR15.Avenue.Increase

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


theorem increase (m₀ : S ⊆ U) (h : Height.Chain κ X Z off)
    (r₀ : ∀ k ∈ Z, k ∈ U ∧ k ∉ S) :
    cash κ X S + Height.surcharge κ Z off ≤ cash κ X U := by
  obtain ⟨z,g,y⟩ := available κ X S
  let θ := Height.choice κ Z off
  let v := fun k => if k ∈ Z then some (θ-off k) else z k
  have l (k) (u : k ∈ Z) : z k = none :=
    Classical.byContradiction fun e => (r₀ k u).2 (g k e).1
  have t (k) (u : k ∈ Z) : v k = some (θ-off k) := ite_eq_left u
  have a (k) (u : k ∉ Z) : v k = z k := ite_eq_right u
  have f : Uses κ X U v := by
    intro k e
    by_cases u : k ∈ Z
    · exact ⟨(r₀ k u).1,h.seen k u⟩
    obtain ⟨x,y⟩ := g k ((a k u) ▸ e)
    exact ⟨m₀ x,y⟩
  have i₀ : extendsCut z v := fun k e => a k (fun u => e (l k u))
  have b₀ := (add_le_add le_rfl (h.lower (a:=θ) t)).trans
    ((deposit i₀ a l h.valid).trans f.le)
  have b₁ := grow κ X m₀
  rw [Height.surcharge]
  unfold θ at b₀
  omega


end NR15.Avenue
