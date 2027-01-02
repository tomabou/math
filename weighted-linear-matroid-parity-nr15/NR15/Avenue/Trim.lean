import NR15.Avenue.Range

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


def endAt (a : Deck F n) (X : List (Fin n)) (i : Fin n) (u : ℕ) :=
  Nat.findGreatest (fun d => touched a X i (d-1)) u

theorem end_le (a : Deck F n) (X : List (Fin n)) (i : Fin n) (u : ℕ) :
    endAt a X i u ≤ u := Nat.findGreatest_le _

theorem touched_iff (e : Firm a χ) (u₀ : u ≤ high a i) (l₀ : d < u) :
    touched a X i d ↔ d < endAt a X i u := by
  refine ⟨fun z => Nat.le_findGreatest (P:=fun d => touched a X i (d-1)) l₀ z,?_⟩
  intro g
  have m : touched a X i (endAt a X i u - 1) :=
    Nat.findGreatest_of_ne_zero (P:=fun t => touched a X i (t-1)) (n:=u)
      (m:=endAt a X i u) rfl (by omega)
  obtain ⟨j,l,w⟩ := m
  have := end_le a X i u
  exact ⟨j,l,e.subset (by omega) (by omega) w⟩

def lost (a b : Deck F n) (L : List (Stroke F n)) (i : Fin n) (u : ℕ) :=
  min (width a b L i) u

def unmarked (a : Deck F n) (X : List (Fin n)) (i : Fin n) (u : ℕ) :=
  u - endAt a X i u

theorem cover_split (x : ℤ) (e : l ≤ u) (v : r ≤ u) :
    #(Mouth.focus a π i u x) ≤ #(reach a π i l r x) + l + (u-r) := by
  have h : Mouth.focus a π i u x ⊆ reach a π i l r x ∪ range l ∪ Ico r u := by
    intro d y
    simp only [Mouth.focus,reach,mem_filter,mem_range,mem_Ico,mem_union] at y ⊢
    by_cases z : d < l
    · exact .inl (.inr z)
    by_cases v : d < r
    · exact .inl (.inl ⟨⟨le_of_not_gt z,v⟩,y.2⟩)
    exact .inr ⟨le_of_not_gt v,y.1⟩
  exact (card_le_card h).trans <| (card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans_eq (by rw [card_range])) (Nat.card_Ico ..).le)


end NR15.Avenue
