import NR15.Volume.Sum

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


def fallen (p : Scale) (L : List (Stroke F n)) := events p (fun _ => True) L
def formed (p : Scale) (P : Ridge.Layer n → Prop) (L : List (Stroke F n)) :=
  events p P (reverse L)
def lighter (p : Scale) (L : List (Stroke F n)) :=
  formed p (fun e => mass p e.2 ≤ p.2.2) L
def missed (p : Scale) (X : List (Fin n)) (e : Ridge.Layer n) :=
  p.2.2 < mass p e.2 ∧ ¬∃ j ∈ X, j ∈ e.2
def cold (p : Scale) (X : List (Fin n)) (L : List (Stroke F n)) :=
  formed p (missed p X) L

theorem formed_append (p : Scale) (P : Ridge.Layer n → Prop) (L₁ L₂ : List (Stroke F n)) :
    formed p P (L₁++L₂) = formed p P L₁ + formed p P L₂ := by
  rw [formed,Ridge.reverse,List.reverse_append,List.map_append,events_append,add_comm]
  rfl

theorem formed_one (q : r₀.Valid) (p : Scale) (P : Ridge.Layer n → Prop) :
    formed p P [r₀] = weigh p (fun i => if P (point r₀.right i 0) then r₀.rise i else 0) :=
  events_one p P _ (Stroke.reverse q)

theorem fallen_one (q : r₀.Valid) (p : Scale) : fallen p [r₀] = weigh p r₀.fall := by
  simp [fallen,events_one _ _ _ q]

theorem fallen_append (p : Scale) (L₁ L₂ : List (Stroke F n)) :
    fallen p (L₁++L₂) = fallen p L₁ + fallen p L₂ := events_append .. 

theorem width_le (p : Scale) (q : Trail a b L) :
    weigh p (width a b L) ≤ fallen p L := by
  apply mono
  intro i
  simpa [number] using (q.charge i).length_le

theorem small_le (p : Scale) (q : Trail a b L) :
    weigh p (Rim.small p b (future b L)) ≤ lighter p L := by
  rw [eq_future q]
  apply mono
  intro i
  rw [Rim.small,← Nat.card_Ico]
  apply number_ge q.rev
  intro d w
  obtain ⟨l,v⟩ := mem_Ico.mp w
  exact ⟨v,le_of_not_gt (fun h => l.not_gt (Big.to_cut ⟨v,h⟩))⟩


end NR15.Volume
