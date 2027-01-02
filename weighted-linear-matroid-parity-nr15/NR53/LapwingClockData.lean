import NR53.WideLabLedgerCrop
import NR53.InitLabPeriodMotionSites

/-! Relate each stored price to the duration of its hidden component, before the upper tree is rebuilt. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}

variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}

open Front Phys Branched
variable {Y₀' : (Fin n → F) →ₗ[F] (Fin n → F)}
  {R₀ : Matrix (Fin m) (Fin m) F}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
variable {len len' : Mem ℕ} {lit : Mem Bool}
  {c' : Upper (Fin t)} {β : Spin.Structure (Fin m)} {d₀ : ℤ}
  {board : Cabinet F} {stock : Rescan.Period.Stock F}

def Timed (c : Upper (Fin m)) (len : Mem ℕ) :=
  ∀ l β, c.Site l β → ∀ i ∈ β.zone, (len i.val : ℤ) = l

theorem timed_of_duration (q : Durations stock board ρ c) :
    Timed c (currentLengths m board) := by
  intro a b h
  obtain ⟨_,_,_,_,r⟩ := q.exactSite a b h
  exact r

theorem Timed.crop (u : Timed c len) (w : UpperFrame f c c')
    {ln : Mem ℕ} (read : ∀ i : Fin t, ln i.val = len (f i).val) :
    Timed c' ln := by
  intro a b s i h
  rw [read]
  induction w with
  | real => exact False.elim s
  | cut _ g =>
    obtain ⟨rfl,rfl⟩ := s
    exact u _ _ ⟨rfl,rfl⟩ _ (g.mem.mp h)
  | merge _ _ l r =>
    rcases s with s|s
    · exact l (fun _ _ a => u _ _ (.inl a)) s
    exact r (fun _ _ a => u _ _ (.inr a)) s
  | rise _ _ z => exact z u s

structure AtClock (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (lit : Mem Bool) (ρ : Fin m → Fin m) (π χ : Fin m → ℤ) (len : Mem ℕ) : Prop where
  valid : ∀ g, B.legal g (D g)
  reach : ∀ g, B.area g ⊆ Set.range e
  cut : ∀ i : Fin m, lit i.val = true ↔ ∃ g, e i ∈ B.area g
  pin : ∀ g i, e i ∈ B.area g → e (ρ i) = (D g).pin
  fee : ∀ g i, e i ∈ B.area g →
    π i = stretch (edge (B.axis g) (D g).pin (B.price g)) (D g).pin (len i.val : ℤ) (e i)
  hue : ∀ g i, e i ∈ B.area g → χ i = edge (B.axis g) (D g).pin B.side (e i)

end NR53.Wedge.Spin.Deferred.Ledger
