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
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}
open Finset
variable {t k₁ k₂ : ℕ}

def lengthAt (κ : Archive F I) (o : ℕ) := (κ.flags o).2.2.2.1
def After (κ : Archive F I) (i : I) (m n : ℕ) :=
  m ≤ n ∧ n < κ.count ∧ κ.zone n i ∧ ∀ t, m ≤ t → t < n → ¬ κ.zone t i
def Edge (κ : Archive F I) (m n : ℕ) :=
  ∃ i, κ.zone m i ∧ After κ i (m+1) n
def Next (κ : Archive F I) (cut : ℕ → Option ℤ) (α : Structure I) (m : ℕ)
    (θ : Option ℤ) :=
  ∀ i ∈ α.zone, ∀ n, After κ i (m+α.nodes) n → cut n = θ

theorem zone_sub (e : Kept κ.Known b₀ m α π p s P B)
    (a : m ≤ n) (b : n < m+α.nodes) (c : κ.zone n i) : i ∈ α.zone := by
  induction e with
  | void | pair => simp [Structure.nodes] at b; omega
  | @merge m α β _ _ _ _ _ _ _ _ _ _ d f =>
    simp only [Structure.nodes] at b
    rcases lt_or_ge n (m+α.nodes) with h|h
    · exact Or.inl (d a h)
    · exact Or.inr (f h (by omega))
  | @raise m α _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z h =>
    simp only [Structure.nodes] at b
    by_cases l : n = m+α.nodes
    · subst n; exact (z.area i).mp c
    · exact h a (by omega)
  | adjust _ _ _ h => exact h a b

theorem Next.left (w : Next κ cut (.merge α β) m θ)
    (h : Kept κ.Known b₀ (m+α.nodes) β π p s P B) (d : Disjoint α.zone β.zone) :
    Next κ cut α m θ := by
  intro i e n z
  apply w i (.inl e)
  simp only [Structure.nodes]
  refine ⟨?_,z.2.1,z.2.2.1,fun j a b => z.2.2.2 j (by omega) b⟩
  rw [← Nat.add_assoc]
  exact le_of_not_gt fun t =>
    Set.disjoint_left.mp d e (zone_sub h z.1 t z.2.2.1)

theorem Next.right (w : Next κ cut (.merge α β) m θ) :
    Next κ cut β (m+α.nodes) θ := by
  intro i e n z
  exact w i (.inr e) n (by simpa [Structure.nodes,Nat.add_assoc] using z)

theorem before (k : κ.Known (m+α.nodes) α.zone π p s l j v B) (cut : ℕ → Option ℤ) :
    Next κ cut α m (cut (m+α.nodes)) := by
  intro i f n h
  have a := h.1
  exact congrArg cut (le_antisymm (le_of_not_gt
    (fun e => h.2.2.2 _ le_rfl e ((k.area i).mpr f))) a)


end NR15.Height
