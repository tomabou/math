import FastLDMI.Blocking.Travel

/-! Each successful comparison consumes at least one unit of live
capacity per layer. Cursor credits are bounded by the rectangle areas. -/

namespace FastLDMI.Blocking.Root
open Finset

variable {K : Type} [Field K] {m n k : ℕ} {s : Shape n}

noncomputable section
open scoped Classical

def population (R : Reach (Fin n)) := (univ.filter R.live).card

theorem population_le (R : Reach (Fin n)) : population R ≤ n := by
  simpa using card_le_card (filter_subset R.live univ)

theorem Survives.consumes {R S : Reach (Fin n)} {i j} (h : Survives R S i j) :
    population S + 1 ≤ population R := by
  apply card_lt_card
  constructor
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ u,h.live (mem_filter.mp hu).2⟩
  · intro bad
    exact h.first_dies (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ i,R.left h.pivot⟩))).2

namespace Shape

def mass (K : Type) [Field K] : {n : ℕ} → (s : Shape n) → Web K s → ℕ
  | _,.base n,a => population ((base n).flow K a)
  | _,.step s n,w => s.mass K w.1 + population ((s.step n).flow K w)

theorem mass_le (w : Web K s) : s.mass K w ≤ s.size := by
  induction s with
  | base n => exact (population_le _).trans (Nat.le_succ _)
  | @step m s n ih =>
    rw [mass,size]
    exact Nat.add_le_add (ih w.1) ((population_le _).trans (Nat.le_succ _))

theorem consumes {w : Web K s} {u : Duo n} {a : s.Path} (h : s.Route K w u a) :
    s.mass K (s.strip K w u a) + s.height ≤ s.mass K w := by
  induction s with
  | base n => exact (route_survives h).consumes
  | @step m s n ih =>
    have hl := ih (w := w.1) (u := a.2) (a := a.1) h.1
    have hr := (route_survives h).consumes
    rw [mass,mass,height,add_add_add_comm]
    exact Nat.add_le_add hl hr

end Shape
end

namespace Deck

def reserve : {n : ℕ} → {s : Shape n} → Deck K k s → ℕ
  | _,_,.base _ => 0
  | _,_,.step d _ t _ => d.reserve + credit t

theorem Valid.reserve_le {d : Deck K k s} (h : d.Valid) :
    d.reserve ≤ s.size ^ 2 := by
  induction d with
  | base l => exact Nat.zero_le _
  | @step m n s d b t l ih =>
    have bound : credit t ≤ n*m := by
      have lim (i : Fin n) (_ : i ∈ univ) : (t i).length ≤ m := by
        simpa using (h.2.1 i).1.tail.length_le
      simpa [credit] using sum_le_sum lim
    rw [reserve,Shape.size]
    have := s.width
    have := ih h.1
    nlinarith

end Deck
end FastLDMI.Blocking.Root
