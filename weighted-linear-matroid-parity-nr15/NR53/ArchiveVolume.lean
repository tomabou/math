import NR53.ArchiveDense

/-! Each painted address contributes at most one new record. Repeated endpoints never increase the estimate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}
open Phys.Uncut EchoCheck Pulse.Journal
variable {x y : Cabinet F} {d₁ : MapData F} {ν : Stream.Stamp}
open Skew Skew.Hubs
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → Wedge.FamilyOut F (Fin n)}

open scoped Classical in
theorem paint_bound (n k : ℕ) (x y : Mem (File X)) (g : ℕ → Bool × ℕ)
    (u : ∀ i, (y i).1 ≤ (x i).1+1) :
    volume n (paint x y g k) ≤ volume n x+k := by
  have a : ((range n).filter (Named g k)).card ≤ k := by
    have d : (range n).filter (Named g k) ⊆ (range k).image (fun i => (g i).2) := by
      intro i h
      obtain ⟨j,r,_,b⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨j,mem_range.mpr r,b⟩
    exact (card_le_card d).trans (card_image_le.trans (card_range k).le)
  calc
    _ ≤ ∑ i ∈ range n, ((x i).1 + if Named g k i then 1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      rw [paint_value]
      split
      · exact u _
      exact le_rfl
    _ = volume n x + ((range n).filter (Named g k)).card := by
      rw [sum_add_distrib,← sum_filter]
      simp [volume]
    _ ≤ _ := Nat.add_le_add_left a _

end NR53.Front.Archive
