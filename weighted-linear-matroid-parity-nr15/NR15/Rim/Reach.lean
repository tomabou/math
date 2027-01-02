import NR15.Rim.Through

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
variable {r₀ : Bool}

open Matrix
variable {a₀ a₁ : Deck F n} {L : List (Stroke F n)}
  {G : Matrix (Fin n) (Fin n) F} {w : Glass F}


namespace Passage
variable (j₁ : Passage p a₀ a₁ χ π L G z w f u b t H N D)
include j₁

theorem span (i) : width a₀ a₁ L i ≤ t := (j₁.actual.trail.bound _).trans j₁.size

theorem scope : Scope p a₁ χ (width a₁ a₀ (reverse L)) t := by
  refine ⟨j₁.after,j₁.actual.trail.rev.closed,?_,j₁.budget⟩
  intro i
  exact (j₁.actual.trail.rev.bound _).trans (by simpa [Ridge.reverse] using j₁.size)

theorem view : ∃ h, Sight p a₁ χ (width a₁ a₀ (reverse L)) t h (w,lead p w t) :=
  guide j₁.upper j₁.scope (j₁.pos.trans_le j₁.rows.1)

theorem success (A : Grid F) (X : ℕ → Fin n → F) (k : Lists A u b X) :
    Lists (drive (task p z w f A u b t H)) u b (fun l => G *ᵥ X l) := by
  obtain ⟨h,e⟩ := j₁.view
  let v := task p z w f A u b t H
  have d := read_down (s:=(z,0,0)) j₁.lower j₁.before j₁.actual.trail.closed j₁.rows k j₁.span
  have g := read_up e j₁.rows (splice j₁.actual d)
  have l := e.marks j₁.price j₁.pos j₁.rows j₁.shade (lifted (right v)) b H
  exact l.done g (l.fits (j₁.depth _ e.chief) j₁.slab j₁.fits j₁.window j₁.horizontal j₁.vertical)

end Passage


end NR15.Rim
