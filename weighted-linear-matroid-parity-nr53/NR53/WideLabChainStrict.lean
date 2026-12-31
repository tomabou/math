import NR53.WideLabChainLevels
import NR53.WideLabTrialBorders

/-! Adjacent lower slots are strict descendants of the same cut. The extra cut slot is isolated on both sides. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut

variable {z : Sheet}

variable {a₀ : Raw}

open Agenda Pack

open Replace.Adaptive
variable {s : Script} {x y : Grid F}

variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Strip} {u : Mem ℕ} {δ : ℝ}

variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}

variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {l₀ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns

variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}

theorem strict_range (h : Adjacent μ o) (v : Pegged μ ω)
    (u : Fenced μ γ base) (s : Source x₁ B γ j₁ κ ω base) :
    ∃ g, base g ≤ o ∧ o+1 < base g + (γ g).nodes := by
  have y := h.next
  rw [v.count] at y
  have a := Nat.lt_of_succ_lt y
  obtain ⟨g,e⟩ := s.seen o a
  obtain ⟨b,c⟩ := ((s.ends g).2 _ a).mp e
  have t := h.free
  have f := u g
  refine ⟨g,b,?_⟩
  by_contra! p
  rcases (show o = base g+(γ g).nodes ∨ o+1 = base g+(γ g).nodes by omega) with r|r
  · rw [r,f.1] at t
    contradiction
  have k := f.2 (by omega)
  rw [← r] at k
  exact Bool.false_ne_true (t.symm.trans k)

end NR53.Wedge.Spin.Deferred.Ledger.Masks
