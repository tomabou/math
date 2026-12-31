import NR53.PrintArea
import NR53.PrintView

/-! The physical matrix given by the search is the one recovered from the actual local plates. Only complete original pairs occur inside branches. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)

def Twin (a : Layout p S n) (s : Fin n → ℤ) :=
  ∀ i, s (a.leg (i,false)) = s (a.leg (i,true))

theorem located_pair (t : Twin (layout τ) s)
    (v : Reader.Visible (Recording.label τ) π q s (Set.range (layout τ).leg) C B α) :
    Aligned (layout τ) α ∧ α.uniform s := by
  have same (i j) (d : Recording.label τ i = Recording.label τ j) :
      τ.name i = τ.name j := by simpa [Recording.label] using congrArg τ.name d
  refine ⟨⟨v.area,fun V => v.links.closed (fun i j h => ?_)⟩,v.links.charge ?_⟩
  · simp only [from_leg,same _ _ h]
  intro i h j _ e
  rw [v.area,on_leg] at h
  obtain ⟨k,l⟩ := h
  have r := (same i j e).symm.trans l
  have y : s (τ.fst (rc k)) = s (τ.snd (rc k)) := t k
  rcases τ.pairs i l with v|v <;> rcases τ.pairs j r with w|w <;> rw [v,w] <;> first | rfl | exact y | exact y.symm

def nowPrice (n : ℕ) (z : Depot F) := evalAt n z.1.1.2

end NR53.Branched
