import NR15.Height.Score

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}

/-- Each nonempty cut concerns a recorded node containing a mark. -/
def Chosen (κ : Archive F I) (cut : ℕ → Option ℤ) (α : Structure I) (X : List I) :=
  ∀ k < κ.count, (∀ i, κ.zone k i → i ∈ α.zone) →
    cut k ≠ none → ∃ i ∈ X, κ.zone k i

def beginAt (κ : Archive F I) (k : ℕ) := (κ.flags k).2.2.1

theorem Chosen.left (g : Chosen κ cut (.merge α β) (X++Y))
    (d : Disjoint α.zone β.zone) (b : Pick β Y) :
    Chosen κ cut α X := by
  intro k e a h
  obtain ⟨i,w,v⟩ := g k e (fun j m => Or.inl (a j m)) h
  exact ⟨i,(List.mem_append.mp w).resolve_right (fun r =>
    Set.disjoint_left.mp d (a i v) (b.belongs i r)),v⟩

theorem Chosen.right (g : Chosen κ cut (.merge α β) (X++Y))
    (d : Disjoint α.zone β.zone) (b : Pick α X) :
    Chosen κ cut β Y := by
  intro k e a h
  obtain ⟨i,w,v⟩ := g k e (fun j m => Or.inr (a j m)) h
  exact ⟨i,(List.mem_append.mp w).resolve_left (fun r =>
    Set.disjoint_left.mp d (b.belongs i r) (a i v)),v⟩

theorem Chosen.here (g : Chosen κ cut α X) (a : κ.Known m α.zone π p s l j v B)
    (h : X = []) : cut m = none := by
  by_contra b
  obtain ⟨i,u,_⟩ := g m a.valid (fun i => (a.area i).mp) b
  simp [h] at u


end NR15.Height
