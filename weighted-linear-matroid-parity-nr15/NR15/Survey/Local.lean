import NR15.Survey.Large

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}


variable {S J₀ : Set (Fin n)} {z : Ridge.Layer n}
open NR15.Descent NR15.Ascent


theorem expand (p : Scale) (g : Fin n → ℕ) (v : ℕ) :
    weigh p (fun i => v * g i) = v * weigh p g := by
  rw [weigh,weigh,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

theorem unit_bill (p : Scale) (X : List (Fin n)) (w : r₀.Valid)
    (c : ∀ i ∉ S, r₀.rise i = 0) (q : 0 < mass p S) :
    payments p X [r₀] ≤ total p n * lighter (placed p S) [r₀] +
      2 * (total p n * p.2.2) * hits (placed p S) X [r₀] := by
  apply le_trans (mono (p := p) (single p S X _ w))
  rw [plus,expand,lighter,formed_one w]
  simp only [hits,List.map_singleton,List.sum_singleton]
  refine Nat.add_le_add ?_ (heavy p S X _ c q)
  apply le_of_eq
  congr 1
  unfold weigh
  apply sum_congr rfl
  intro i _
  apply congrArg₂ (· * ·) rfl
  dsimp only
  split <;> rename_i z <;> simp [z]

theorem round_bill (p : Scale) (X : List (Fin n)) (w : Trail a b L)
    (c : ∀ i ∉ S, Bank.Quiet L i) (q : 0 < mass p S) :
    payments p X L ≤ total p n * lighter (placed p S) L +
      2 * (total p n * p.2.2) * hits (placed p S) X L := by
  induction w with
  | nil => simp [payments,credits,weigh,losses,Ridge.reverse]
  | @cons _ e L h _ ih =>
    have b := unit_bill p X h (S := S) (fun j a => by
      have u := (c j a e List.mem_cons_self).2
      have w := h.exclusive j
      have r := h.height j
      omega) q
    have a := ih (fun j z l k => c j z _ (List.mem_cons_of_mem _ k))
    rw [show e::L = [e]++L from rfl,credits_add,lighter,formed_append,hits_add,mul_add,mul_add]
    exact (Nat.add_le_add b a).trans_eq (add_add_add_comm ..)


end NR15.Volume
