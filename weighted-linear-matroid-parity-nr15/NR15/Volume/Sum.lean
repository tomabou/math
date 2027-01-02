import NR15.Avenue.Pay
import NR15.Compact.Send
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


def weigh (p : Scale) (g : Fin n → ℕ) := ∑ i, value p i.val * g i

theorem mono {v₁ : Fin n → ℕ} (z : ∀ i, g i ≤ v₁ i) : weigh p g ≤ weigh p v₁ :=
  sum_le_sum fun i _ => Nat.mul_le_mul_left _ (z i)

theorem plus (p : Scale) (g v₁ : Fin n → ℕ) :
    weigh p (fun i => g i + v₁ i) = weigh p g + weigh p v₁ := by
  simp [weigh,mul_add,sum_add_distrib]

def number (P : Ridge.Layer n → Prop) (L : List (Stroke F n)) (i : Fin n) :=
  ((losses L i).filter fun z => decide (P z)).length

def events (p : Scale) (P : Ridge.Layer n → Prop) (L : List (Stroke F n)) :=
  weigh p (number P L)

theorem events_append (p : Scale) (P : Ridge.Layer n → Prop) (L₁ L₂ : List (Stroke F n)) :
    events p P (L₁++L₂) = events p P L₁ + events p P L₂ := by
  unfold events
  rw [← plus]
  congr 1
  ext i
  simp [number,losses]

theorem events_one (p : Scale) (P : Ridge.Layer n → Prop) (r : Stroke F n) (q : r.Valid) :
    events p P [r] = weigh p (fun i => if P (point r.left i 0) then r.fall i else 0) := by
  unfold events
  congr 1
  ext i
  have e : r.fall i = 0 ∨ r.fall i = 1 := by have := q.down.one i; omega
  rcases e with z|z <;> simp [number,losses,vanished,Ridge.strip,z,List.range_succ] <;> split <;> simp_all

theorem number_ge (q : Trail a b L) (e : ∀ d ∈ E, d < width a b L i ∧ P (point a i d)) :
    #E ≤ number P L i := by
  let u := (List.range (width a b L i)).filter fun d => decide (P (point a i d))
  have w : E ⊆ u.toFinset := by
    intro d z
    simp [u,(e d z).1,(e d z).2]
  apply (card_le_card w).trans
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have x := ((q.charge i).filter (fun z => decide (P z))).length_le
  simpa [number,Ridge.strip,List.filter_map,u,Function.comp_def] using x


end NR15.Volume
