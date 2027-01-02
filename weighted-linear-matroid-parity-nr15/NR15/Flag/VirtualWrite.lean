import NR15.Flag.VirtualRoutes
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Upper.Align NR15.Root.Mid NR15.Flag.Lobby NR53.Branched.Refill
variable {relation : Fin n → Fin n → Prop} {z : Shelf F} {fee : Mem ℤ}
    {χ : Fin n → Bool} {K : Form F (Fin n → F)}
open NR15.Flag.Glass NR53.Branched.UpperFile
namespace Registry
variable {a : Ids} {i₀ : ℕ}


abbrev Lines (F : Type) := Mem Replace.Directive × Grid F

def writeAt (X : Lines F) (i : ℕ) (d : Replace.Directive) (v : Mem F) : Lines F :=
  (store X.1 i d, store X.2 i v)

def readAt (X : Lines F) (i : ℕ) := (X.1 i,X.2 i)

theorem read_same (X : Lines F) (i : ℕ) (d : Replace.Directive) (v : Mem F) :
    readAt (writeAt X i d v) i = (d,v) := by simp [readAt,writeAt]

theorem read_other (X : Lines F) (d : Replace.Directive) (v : Mem F) (h : k ≠ o) :
    readAt (writeAt X o d v) k = readAt X k := by simp [readAt,writeAt,store,h]

def insertAt (b : Routes) (μ : Replace.Packet F) (k : ℕ) (X : Lines F) :=
  writeAt X (b.2.1 k) (μ.2.1.2 k) (μ.2.2 k)

def includeAt (b : Routes) (z : Shelf F) (k : ℕ) (X : Lines F) :=
  if alive b k then writeAt X (b.2.2 k) (directive z b.1 (picked b k)) (raw (picked b k))
    else X

def blank (F : Type) [Field F] : Lines F :=
  ((fun _ => (0,(fun _ => 0),0,0,(fun _ => false))),fun _ _ => 0)

def firstPass (b : Routes) (μ : Replace.Packet F) :=
  scan (blank F) (insertAt b μ) μ.1

def emitted (b : Routes) (z : Shelf F) :=
  scan (firstPass b z.old) (includeAt b z) b.1.1.1

def tape (b : Routes) (z : Shelf F) : Replace.Packet F :=
  (amount z b,(z.width,(emitted b z).1),(emitted b z).2)

variable {b₀ : Routes}

theorem insert_read (a : o < μ.1)
    (d : ∀ i < μ.1, o ≠ i → b₀.2.1 o ≠ b₀.2.1 i) :
    readAt (firstPass b₀ μ) (b₀.2.1 o) = (μ.2.1.2 o,μ.2.2 o) := by
  have h (l : ℕ) (e : o < l) (i : l ≤ μ.1) :
      readAt (scan (blank F) (insertAt b₀ μ) l) (b₀.2.1 o) = (μ.2.1.2 o,μ.2.2 o) := by
    induction l with
    | zero => omega
    | succ l ih =>
      rw [scan,insertAt]
      by_cases u : o = l
      · subst o;exact read_same _ _ _ _
      rw [read_other _ _ _ (d l i u)]
      exact ih (by omega) (by omega)
  exact h _ a le_rfl

theorem include_miss (d : ∀ i < b₀.1.1.1, alive b₀ i → o ≠ b₀.2.2 i) :
    readAt (emitted b₀ z) o = readAt (firstPass b₀ z.old) o := by
  have h (l : ℕ) (i : l ≤ b₀.1.1.1) :
      readAt (scan (firstPass b₀ z.old) (includeAt b₀ z) l) o =
      readAt (firstPass b₀ z.old) o := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [scan,includeAt]
      split
      · next u => rw [read_other _ _ _ (d _ i u)];exact ih (by omega)
      exact ih (by omega)
  exact h _ le_rfl

theorem include_read (a : o < b₀.1.1.1) (h : alive b₀ o)
    (d : ∀ i < b₀.1.1.1, alive b₀ i → b₀.2.2 o = b₀.2.2 i → o = i) :
    readAt (emitted b₀ z) (b₀.2.2 o) =
      (directive z b₀.1 (picked b₀ o), raw (picked b₀ o)) := by
  have h₀ (l : ℕ) (e : o < l) (i : l ≤ b₀.1.1.1) :
      readAt (scan (firstPass b₀ z.old) (includeAt b₀ z) l) (b₀.2.2 o) =
        (directive z b₀.1 (picked b₀ o), raw (picked b₀ o)) := by
    induction l with
    | zero => omega
    | succ l ih =>
      rw [scan,includeAt]
      by_cases u : o = l
      · subst l;rw [ite_eq_left h,read_same]
      split
      · next y =>
        rw [read_other _ _ _ (fun t => u (d l i y t))]
        exact ih (by omega) (by omega)
      exact ih (by omega) (by omega)
  exact h₀ _ a le_rfl

end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

