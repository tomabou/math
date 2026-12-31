import NR53.InitLabPeriodCards

/-! A trail ends exactly at the small and large cut levels or at a real pair. The generated tag family records which alternative occurred. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}

variable {c : Stock F}

inductive Trail (c : Stock F) (t₁ : Palette n m) (γ : Fin n → Bool)
    (s π : Fin n → ℤ) (H : ℕ) :
    ℕ → (Fin n → ℤ) → (Fin n → Pile F) → Fin n → Set (Fin n) → Prop
  | ordinary {D : ℕ} {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {P : FamilyOut F (Fin n)}
      (size : TwoAxes L) (real : LeafMark c t₁ u j)
      (metadata : Assigned t₁ π u j L) (tree : Shelf s p u j L P) :
      Trail c t₁ γ s π H (D+1) p u j L
  | compressed {D : ℕ} {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)}
      (tree : LongCard c t₁ s p u j L) :
      Trail c t₁ γ s π H (D+1) p u j L
  | archived {D : ℕ} {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {A₀ : Tagged F (Fin n) (Fin m)}
      (tree : ShortCard c t₁ γ s p u j L H A₀) :
      Trail c t₁ γ s π H (D+1) p u j L
  | opened {D : ℕ} {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {B : Plate F n} {t : ℕ} {P : FamilyOut F (Fin n)}
      (wide : ¬ TwoAxes L) (more : c.mark j.val < (u j).2.1)
      (tree : PlainCard B s p u j L t P)
      (lower : ∀ i ∈ centers B.pin L, Trail c t₁ γ s π H D B.price B.old i (B.cell i)) :
      Trail c t₁ γ s π H (D+1) p u j L

inductive Produced (c : Stock F) (t₁ : Palette n m) (γ : Fin n → Bool)
    (s : Fin n → ℤ) (H : ℕ) :
    (Fin n → ℤ) → (Fin n → Pile F) → Fin n → Set (Fin n) →
    Tagged F (Fin n) (Fin (m+n)) → Prop
  | ordinary {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {A : Tagged F (Fin n) (Fin (m+n))}
      (size : TwoAxes L) (real : LeafMark c t₁ u j)
      (tagged : TaggedTree t₁ γ s p u j L A) :
      Produced c t₁ γ s H p u j L A
  | compressed {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)}
      (tree : LongCard c t₁ s p u j L) :
      Produced c t₁ γ s H p u j L (Recover.Virtual.tagged F m p s j L)
  | archived {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {A₀ : Tagged F (Fin n) (Fin m)}
      (tree : ShortCard c t₁ γ s p u j L H A₀) :
      Produced c t₁ γ s H p u j L (extendIds A₀)
  | opened {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {B : Plate F n} {a : Partition n} {t : ℕ} {P : FamilyOut F (Fin n)}
      {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
      (wide : ¬ TwoAxes L) (more : c.mark j.val < (u j).2.1)
      (tree : OpenCard B a γ s p u j L t P)
      (lower : ∀ i ∈ centers B.pin L,
        Produced c t₁ γ s H B.price B.old i (B.cell i) (Q i)) :
      Produced c t₁ γ s H p u j L (a.session B j L Q)

end NR53.Branched.Rescan.Period
