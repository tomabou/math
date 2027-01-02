import NR15.Avenue.Limit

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

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


theorem above (q : Route κ c σ i 0 κ.count f) (h : d < high c i)
    (u₀ : f d ≤ k) (y₀ : k < κ.count) (z : κ.zone k i) :
    ∃ l ≤ d, f l = k := by
  induction d with
  | zero =>
    have w₀ := q.gap 0 h
    exact ⟨0,le_rfl,u₀.eq_or_lt.resolve_right (fun l => w₀.2 k l y₀ z)⟩
  | succ d ih =>
    rcases u₀.eq_or_lt with a|a
    · exact ⟨d+1,le_rfl,a⟩
    have r₀ : f d ≤ k := le_of_not_gt (fun l => (q.gap _ h).2 k a l z)
    obtain ⟨m,u,g⟩ := ih (by omega) r₀
    exact ⟨m,by omega,g⟩

theorem count_le (r₀ : Firm c χ) (q : Route κ c σ i 0 κ.count f)
    (z : Route κ c σ j 0 κ.count v)
    (h : d < high c i) (u₀ : l < high c j) (w₀ : f d = v l) : d ≤ l := by
  have m : j ∈ zone c d i :=
    (support q r₀.toAligned h _).mp (w₀.symm ▸ (support z r₀.toAligned u₀ j).mpr ⟨u₀.le,rfl⟩)
  have y₀ : (range d).image f ⊆ (range l).image v := by
    intro k p
    obtain ⟨x,b,rfl⟩ := mem_image.mp p
    have b := mem_range.mp b
    have w := order q b h
    have a := q.stamp _ (b.trans h)
    have j₁ := (support q r₀.toAligned (b.trans h) j).mpr (r₀.subset b.le h.le m)
    obtain ⟨u,k,e⟩ := above z u₀ (w₀.symm.trans_lt w).le a.2.1 j₁
    exact mem_image.mpr ⟨u,mem_range.mpr (k.lt_of_ne fun y => by
      rw [y,← w₀] at e;exact w.ne e),e⟩
  have p₁ : Set.InjOn f (↑(range d)) :=
    fun _ u _ v k => unique q ((mem_range.mp u).trans h) ((mem_range.mp v).trans h) k
  have a := (card_le_card y₀).trans card_image_le
  rwa [card_image_of_injOn p₁,card_range,card_range] at a

theorem aligned (r₀ : Firm c χ) (q : Route κ c σ i 0 κ.count f)
    (z : Route κ c σ j 0 κ.count v)
    (h : d < high c i) (u₀ : l < high c j) (w₀ : f d = v l) : d = l :=
  le_antisymm (count_le r₀ q z h u₀ w₀) (count_le r₀ z q u₀ h w₀.symm)


end NR15.Avenue
