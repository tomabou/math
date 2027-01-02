import NR15.Roll.Covered

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}


open NR15.Root.Mid NR53.Branched.UpperFile Circuit
open Phys.Reader.Collect.Balance
open Postorder.Split
variable {r₁ r₂ : Fin n → Fin n} {b : Folio F} {i₀ : Refill.Repoint.Input}
  {board old : Flip.Board F} {M₁ N₁ : Mem (Front.Pile F)}
  {rol : ℕ → Grid F → Grid F} {s₀ : Fin n → Bool}

local notation "emb" => (Function.Embedding.refl (Fin n))
open Elim Crop Circuit NR53.Repair.Actual.Retie
variable {C P₀ : Matrix (Fin n) (Fin n) F} {T₀ : (Fin n → F) →ₗ[F] (Fin n → F)} {d₀ : Desk F}

variable {q₁ e₁ t t' w₁ w₂ : ℕ} {Y₁ : Grid F} {d₂ : Postorder.Split.Table}
  {J₁ : Mem (Bool × ℕ)} {R₁ : Mem ℕ} {tag₀ : Spin.Archive F (Fin n)}
open Contacts.Remap
open Repair.Actual
open NR15.Root.Shell
variable {N₂ H₂ a₃ h₂ M₂ j₂ : ℕ} {p₃ : Mem ℕ} {D₂ : Postorder.Split.Table}


abbrev Entry (F : Type) :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × Folio F × (Postorder.Split.Table × Mem ℕ) × Notice F ×
    Postorder.Split.Table × Grid F

def launch (N H a h M : ℕ) (b : Folio F) (M₁ N₁ : Mem (Front.Pile F))
    (D₀ : Postorder.Split.Table) (p : Mem ℕ) : Entry F :=
  ((N,H,a,h,M),b,(D₀,p),b.notice,b.raw.plan,(b.probes M₁ N₁).1)

namespace Entry
variable (x : Entry F)
abbrev depth := x.1.2.2.2.1
abbrev side := x.1.2.2.2.2
abbrev book := x.2.1
abbrev track := x.2.2.1
abbrev note := x.2.2.2.1
abbrev outline := x.2.2.2.2.1
abbrev values := x.2.2.2.2.2
abbrev series := x.outline.1
abbrev length := x.book.width
def lookup := reps x.series (keys x.note x.outline)
def early := Pull.before x.book.desk x.series x.values
def data := insert x.series x.length x.lookup x.early
def later := transform x.length x.1.1 x.1.2.1 x.1.2.2.1 (x.depth+1) x.side x.series
  x.book.tape x.track.1 x.track.2 x.book.cold x.data
end Entry

def close (x : Entry F) := expose x.series x.length x.lookup x.early x.later

structure Ready (N H a h M j : ℕ) (x : Entry F) : Prop where
  numbers : x.1 = (N,H,a,h,M)
  panel : NR15.Shuttle.Panel x.book.desk x.length (H*H) j
  bulk : NR15.Root.Shell.Ready x.length N H a (h+1) M x.series
    x.book.tape x.track.1 x.track.2 x.book.cold x.data

def Bill (δ : ℝ) (N H M j : ℕ) :=
  rollTime δ N H M + 128 * (((N+1:ℕ):ℝ)*(H*H:ℕ)*((j:ℝ)+1))


end NR53.Wedge.Spin.Deferred.Nested.Returning
