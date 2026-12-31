import NR53.BundleFlagsKeep
import NR53.ReserveDirect

/-! Distinct entries are charged by injection into any larger list. This also bounds a brief rank by its logical rank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
open Finset Skew Skew.Hubs

theorem Simple.size_le (u : Simple d₀) (e : ∀ i, occurs d₀ i → occurs d₁ i) :
    d₀.1 ≤ d₁.1 := by
  have h : Set.InjOn d₀.2 (Finset.range d₀.1) :=
    fun i f j g v => u i (Finset.mem_range.mp f) j (Finset.mem_range.mp g) v
  have y : (Finset.range d₀.1).image d₀.2 ⊆ (Finset.range d₁.1).image d₁.2 := by
    intro j t
    obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨k,b,c⟩ := e _ ⟨i,Finset.mem_range.mp a,rfl⟩
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr b,c⟩
  have q := (Finset.card_le_card y).trans Finset.card_image_le
  rwa [Finset.card_image_of_injOn h,Finset.card_range,Finset.card_range] at q

theorem Simple.direct {U H : Type} [Fintype U] {A : NR53.Skew.Family F (Fin n) U} {R : NR53.Skew.Hubs A H}
    {v : NR53.Skew.Hubs.Delayed.Desk F H (Fin n)} {L : Set (Fin n)} {P : Fin n → Prop}
    {r : Mem ℕ} {f : Mem Bool}
    (a : Simple d₀) (e : ∀ i, occurs d₀ i → occurs d₁ i)
    (w : Direct R L P v r d₀ u f)
    (l : ∀ i : Fin n, occurs d₁ i.val → f i.val ≠ true → occurs d₀ i.val) :
    Direct R L P v r d₁ u f :=
  ⟨w.verified,fun i b g t p => w.here i b g (l i t p) p,w.size.trans (a.size_le e)⟩

end NR53.Reserve.Bundle
