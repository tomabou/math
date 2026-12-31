import NR53.ReserveTakeCost

/-! A valid pop removes exactly the intended axis from the obligation set. A rejected pop preserves all outstanding obligations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {d : Ids}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}

def Obligations (R : Hubs D H) (v : Desk F H (Fin n)) (A : Set (Fin n)) (w : Queue F) :=
  Pending R v.M (openSet A v.L) w.2

variable (m₀ : Implements R w₀.1.1 p₀.1.2.2.2 v)
  (f : Files R p₀.2.1) (h : 0 < w₀.2.1.1) (o₀ : Obligations R v A w₀)
include o₀

theorem Obligations.empty (e : w₀.2.1.1 = 0) (i : Fin n) (l : i ∈ A)
    (u : R.permits v.M i) : v.L.used i := by
  have g (j : ℕ) (a : occurs w₀.2.1 j) : False := by
    obtain ⟨k,h,_⟩ := a
    omega
  by_contra a
  rcases o₀.all _ ⟨l,a⟩ u with q|⟨_,_,j,q,_⟩
  · exact g _ q
  · exact g _ q

include m₀ f h

theorem discard_ok (a : Allows A p₀.2.2) (e : permit w₀ p₀ ≠ true) :
    Obligations R v A (w₀.1,rest w₀ p₀) := by
  apply o₀.pop m₀ f h (Set.Subset.refl _)
  intro i l u r
  exact e ((permit_iff m₀ a).mpr ⟨i,r,l.1,u,l.2⟩)

theorem send_ok (a : Fin n) (e : target w₀ = a.val) (s : Station F)
    (l : ∀ i, w.L.used i ↔ i = a ∨ v.L.used i)
    (u : Released R v.M w.M (rest w₀ p₀).1 d₂) :
    Obligations R w A (s,d₂,(rest w₀ p₀).2) := by
  have p : openSet A w.L ⊆ openSet A v.L := fun i h =>
    ⟨h.1,fun q => h.2 ((l _).mpr (.inr q))⟩
  have q : Pending R v.M (openSet A w.L) (rest w₀ p₀) := by
    apply o₀.pop m₀ f h p
    intro i b _ g
    exact b.2 ((l _).mpr (.inl (Fin.ext (g.symm.trans e))))
  exact q.follows u (Set.Subset.refl _)

end NR53.Reserve
