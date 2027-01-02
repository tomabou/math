import NR53.GrebeBook
import NR15.Tier.EiParts
import NR53.PageSaved
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}

open Substitute Substitute.Pool Wedge Wedge.Recover Recovery.Labels
variable {n p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
  {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
  {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {Q : H → Tagged F (Fin n) (Fin p)}
  {Z : Region} {d : H → Option Z.H} {b₀ : H → Set (Fin p)} {cost : Fin p → ℤ}
  {ρ z : Fin n → F} {c e : ℤ} {A : Form F (Fin n → F)}
open scoped Classical


structure Scan (R : Hubs D H) (S : Set H) (pin : Fin n) (π σ : Fin n → ℤ)
    (Q : H → Tagged F (Fin n) (Fin p)) (ρ : Fin n → F) (Z : Region) (d : H → Option Z.H)
    (key : ℕ) (C : Mem Card) (g : Grid F) (w : Mem F) : Prop where
  clean : R.NoInside D.B
  zero : ∀ j ∈ S, Q j ∅ 0 0 1 1
  small : ∀ j ∈ S, UnitAtEmpty (Q j)
  star : ∀ j ∈ S, Realizes π σ (forget (Q j)) (stars F (R.hub j) {i | R.ofAxis i = j})
  prices : ∃ (b : H → Set (Fin p)) (cost : Fin p → ℤ),
    (∀ i ∈ S, Recover.Priced (Q i) (b i) cost) ∧ S.PairwiseDisjoint b
  links : FamilyLinks S Z d
  saved : ∃ (γ : Fin n → Bool) (f : Fin n → Z.I),
    Archive R S π γ C ∧ Match R S γ Z f key ∧
    (∀ i, σ i = sign (γ i)) ∧ Graded D.B γ Bool.not ∧
    (∀ i, ρ i ≠ 0 → γ i = γ pin) ∧
    (∀ i : Fin n, R.ofAxis i ∈ S → w i.val = ρ i) ∧
    ∀ i j : Fin n, R.ofAxis i ∈ S → R.ofAxis j ∈ S →
      R.ofAxis i ≠ R.ofAxis j → γ i = true → γ j = false →
      (if π i + π j = 0 then g i.val j.val else 0) = D.B i j

theorem Scan.read (h : Scan R S pin π σ Q ρ Z d key C g w) :
    Ready (baseOf n key C) R S ∧
    Contact (baseOf n key C) (R.inputRow ρ) S
      (contactsOf n C g w) (!(C pin.val).1.2.1) ∧
    (∀ i, gradeAt n C i.val = π i) ∧ (∀ i, σ i = sign (snapshot n C i.val).2.2) ∧
    Bound (baseOf n key C) Z := by
  obtain ⟨γ,f,t,r,s,y,m,b,j⟩ := h.saved
  have a : Archive (R.inputRow ρ) S π γ C :=
    ⟨t.owner,t.real,t.row,t.price,t.slim,t.tip⟩
  refine ⟨t.ready _,a.contact _ h.clean y m b j,t.recorded,?_,r.fits t⟩
  intro i
  rw [s,captured,t.row]

end NR53.Packing

