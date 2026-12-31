import NR53.InitLabPeriodTickets
import NR53.InitLabPeriodAssembly
import NR53.WideLabVirtualNames

/-! Attach the tagged installation to the stack. The value, prices, realisation and support invariants belong to the same family. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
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
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}

section
variable {A : Tagged F (Fin n) (Fin m)} {Q : Fin n → Tagged F (Fin n) (Fin m)}
  {a : Partition n}
variable {t₀ : Keys n m} {h' : Fin n → Pile F}

structure Certified (t₀ : Keys n m) (p s : Fin n → ℤ) (u : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) (A : Tagged F (Fin n) (Fin m)) : Prop where
  held : t₀.Holds L A
  shelf : Shelf s p u j L (Recover.forget A)

theorem certify (z : a.Splits B L) (o : ∀ i, s i % 2 = 1) (b : 0 < t) (g : j ∈ L)
    (v : ∃ i ∈ L, i ≠ j) (w : ∀ i ∈ L, p i = stretch B.price j t i)
    (d : B.Inside s j L P) (q : Subtrees B s L B.old B.parts)
    (r : Realizes (stretch B.price j t) s P (stars F j L))
    (l : ∀ i ∈ L, (u i).1 = t) (f : B.Points u L)
    (e : ∀ k ∈ centers B.pin L, Certified t₀ B.price s B.old k (B.cell k) (Q k)) :
    Certified t₀ p s u j L (a.session B j L Q) := by
  refine ⟨(Keys.here z (fun k h => (e k h).held)).home z _,?_⟩
  rw [z.forget]
  exact assemble_shelf (h:=B.old) o b g v w d q r l
    ⟨f.exists_at,f.from_old,f.head,f.coeff,f.entry⟩ (fun i h => (e i h).shelf)

end

/-! A real leaf uses its immutable pair ID. A virtual leaf uses the new ID of its selected nonpivot axis. -/
section
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}

structure Palette (n m : ℕ) where
  keys : Keys n (m+n)
  role : Fin n → Option (Fin m)
  virtual : ∀ i, keys.owner (Recover.Virtual.tag m i) = i

namespace Palette
variable (d : Palette n m)

def terminal (F : Type) [Field F] (p s : Fin n → ℤ) (j : Fin n) (L : Set (Fin n)) :=
  match d.role j with
  | some v => ordinary F p s j L (v.castAdd n)
  | none => Recover.Virtual.tagged F m p s j L

def honors (π : Fin n → ℤ) (i j : Fin n) :=
  match d.role j with
  | some v => d.keys.owner (v.castAdd n) = j ∧ d.keys.fee (v.castAdd n) = π i + π j
  | none => d.keys.fee (Recover.Virtual.tag m i) = π i + π j

theorem available (g : j ∈ L) (o : ∃ i ∈ L, i ≠ j)
    (e : ∀ i ∈ L, (u i).1 = 0) (a : ∀ i ∈ L, i ≠ j → d.honors p i j) :
    Certified d.keys p s u j L (d.terminal F p s j L) := by
  unfold terminal
  cases r : d.role j with
  | some v =>
    have y (i) (t : i ∈ L) (f : i ≠ j) :
        d.keys.owner (v.castAdd n) = j ∧ d.keys.fee (v.castAdd n) = p i + p j := by
      simpa only [honors,r] using a i t f
    refine ⟨Keys.Holds.of_smaller (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩) (ordinary_unit p s j L (v.castAdd n))
      (price_ordinary _ _ (fun i h g => (y i h g).2)) ?_,.flat g o e (forget_ordinary _)⟩
    obtain ⟨i,t,f⟩ := o
    exact Set.singleton_subset_iff.mpr (show d.keys.owner (v.castAdd n) ∈ L by rw [(y i t f).1];exact g)
  | none =>
    have y (i) (t : i ∈ L) (f : i ≠ j) :
        d.keys.fee (Recover.Virtual.tag m i) = p i + p j := by
      simpa only [honors,r] using a i t f
    refine ⟨Keys.Holds.of_smaller Recover.Virtual.empty Recover.Virtual.unit
      (Recover.Virtual.priced y) ?_,.flat g o e (Recover.Virtual.forget_tagged _)⟩
    rintro _ ⟨i,v,rfl⟩
    exact show d.keys.owner (Recover.Virtual.tag m i) ∈ L by rw [d.virtual];exact v

end Palette

end

end NR53.Branched.Rescan.Period
