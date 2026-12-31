import NR53.ReserveMates
import NR53.ReserveDirectory

/-! A tabulation of individual hub reads is the exact tape on which the proved union algorithm operates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l h : ℕ}

open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}

def partList (R : Hubs D H) (s : Fin l → Fin n) : List H :=
  List.ofFn fun i => R.ofAxis (s i)

theorem part_tape (h : InputOK R x₀) {s : Fin d.1 → Fin n}
    (e : ∀ i, d.2 i.val = (s i).val+1) :
    hubs x₀ d = Tape.raw (addr R) (partList R s) := by
  apply Prod.ext
  · simp [hubs,Tape.raw,partList]
  funext i
  simp only [hubs]
  by_cases j : i < d.1
  · rw [tab_in _ _ j,Tape.at_id _ (partList R s) _ (by simpa [partList] using j)]
    simp only [partList,List.getElem_ofFn,show d.2 i = _ from e ⟨i,j⟩,
      Nat.add_sub_cancel,h.hub,addr]
  · rw [tab_out _ _ (le_of_not_gt j)]
    simp [Tape.raw,List.getElem?_eq_none (show (partList R s).length ≤ i by
      simpa [partList] using le_of_not_gt j)]

theorem occurs_ofFn {s : Fin d.1 → Fin n} (e : ∀ i, d.2 i.val = (s i).val+1) :
    occurs d (b.val+1) ↔ ∃ i, s i = b := by
  constructor
  · rintro ⟨i,h,v⟩
    exact ⟨⟨i,h⟩,Fin.ext (Nat.add_right_cancel ((e ⟨i,h⟩).symm.trans v))⟩
  · rintro ⟨i,rfl⟩;exact ⟨_,i.isLt,e i⟩

end NR53.Reserve
