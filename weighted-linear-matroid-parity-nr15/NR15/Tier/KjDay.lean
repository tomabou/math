import NR15.Tier.KiDay
import NR15.Tier.KgDay
import NR15.Tier.KhDay
import NR15.Stairs.Log
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Direct
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR53.Recovery NR53.Recovery.Book.Double NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast
open NR53.Recovery.Mid.Fir.Fast.Segments NR53.Contacts NR53.Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {pin : Fin n → Fin n} {R : ℕ} {ξ : Mem ℕ} {live : Mem Bool}

open NR53.Phys.Recording
open scoped symmDiff
variable {p m₀ : ℕ} {S₀ S S' : Selection m₀} {J : Selection p}
  {sub : S ⊆ S₀} {a₀ : Branched.Layout p S n}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {dist : Prices m₀ h} {A' : Mat F m₀ p} {w₀ : Fin p → ℤ}
  {δ : ℤ} {η : Fin n → ℤ}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {i₀ : Fin n}

open NR53.Wedge.Spin.Deferred.Ledger Skew
variable {I : Type} [Fintype I] [DecidableEq I] 
  {u₀ : Parent F I n k (mates (layout t₀))} {D₀ : I → Act F n}
  {log : Binder F} {j₀ : ℕ} {keep : Mem Bool} {answer : Packing.Choice}


open NR53.Repair NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Branched.Restart
open NR15.Flag.Lobby Matrix
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {P₀ : FamilyOut F (Fin n)}
  {E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : Form F (Fin n → F)} {σ : Fin n → ℤ} {α : Spin.Structure (Fin n)}

open NR53.Branched.Rescan.Period.Bound
variable {book : Fin n → ℤ} {V' : Grid F}

variable {z₀ : Shelf F} {g : Pivot.Scroller F}
open NR53.Repair.Actual.Middle.Veil.Pinnacle

open NR15.Flag.Rail
open NR53.Forest NR53.Branched.Events
open Phase Locations Graph
variable {L : TreeData} {paths : Locations m₀ L.1 (NR53.Forest.count L+1)}
    {φ₀ : Fin (NR53.Forest.count L+1) → ℕ}
    {wv : Mem ℤ} {a₂ : Mem ℕ} {h₂ : Mem F} {u₂ : Addr} {D₂ : Postorder.Split.Table}
    {R₀ : ℕ}

variable {t₁ : ℕ}
open Prefixes

open NR15.Root.Cargo NR15.Flag.Macro.Migrate NR15.Flag
open NR53.Branched.Rescan.Renew
variable {side : EntryData F} {f v₁ : Part F n} {ν : Fin n → Prop}
  {mask : Mem Bool} {ℓ : ℕ} {ζ : Upper (Fin n)}
  {κ η : Replace.Packet F}

open NR15.Root.Solo.Relaunch
open NR15.Flag.Tail
open NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {o₀ o₁ x₀ x₁ : Mem Bool} {J' : Selection p}

open NR53.Phys.Bands
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {solver : Sparse.Input F → Sparse.Stage F} {b₁ k₁ mass₀ : ℕ}
  {w₁ : Fin p → ℤ} {u₁ : Cargo.Platform F}
universe ug

open NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR15.Root.Rank
variable {f₁ : Part F n}

open NR15.Stairs
variable {p₁ : Pitch} {solver₁ : Book.Solver F} {u₃ : ℕ} {f₂ : Part F n}
  {c₀ : Mem ℕ} {j₁ : ℕ} {Δ₁ : Set (Fin n)}


abbrev Entry (F : Type) := Cargo.Live F × Mem Bool × Mem Bool
abbrev Output (F : Type) := Bool × Entry F
abbrev Record (F : Type) := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × Entry F

def pack (n d p m₀ N H a b₀ M b₁ : ℕ) (x : Entry F) : Record F :=
  ((n,d,p,m₀),(N,H,a,b₀,M,b₁),x)

def visibleAt (n p : ℕ) (x : Entry F) :=
  Branched.bits (Relaunch.covering n p x.1.2.2.1)

def indexed (n p : ℕ) (x : Entry F) :=
  ids x.1.1.1 (visibleAt n p x) x.1.2.2.2.2.1

def scan (solve : Book.Solver F) (n p N H a b₀ M : ℕ) (x : Entry F) : Packing.Choice :=
  Fast.trial solve (Pivot.inquiry x.1.1 N H a b₀ M (indexed n p x) (visibleAt n p x))

def receiptAt (N H a M : ℕ) (x : Entry F) (ans : Packing.Choice) :=
  process (Pivot.call x.1.1 N H a M ans.2.2 ans.2.1)

def migrate (n d p m₀ N H a b₀ M : ℕ) (x : Entry F) (ans : Packing.Choice)
    (r : Pivot.Receipt F) :=
  dispatchAt n d N H a b₀ M (rinse n p x.1.2.2.1 r.1)
    (Binder.modify (x.1.2.1,r.1.1.owner,r.2)) m₀ x.1.2.2 ans.2.2

def newJ (p : ℕ) (x : Entry F) (ans : Packing.Choice) :=
  nextJ p x.1.2.2 x.2.1 ans.2.2 x.1.1.1.cut

def newO (p : ℕ) (x : Entry F) (ans : Packing.Choice) :=
  nextO p x.2.1 (newJ p x ans) x.2.2

def raised (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (n d p N H a b₀ M b₁ : ℕ) [NeZero n] (y : Cargo.Dispatch F) (o₀ x₁ o₁ : Mem Bool) : Entry F :=
  ((corrected ex solver n d p N H a b₀ M 1 b₁ y.next o₀ o₁,y.archive,y.next.2),x₁,o₁)

def success (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (n d p m₀ N H a b₀ M b₁ : ℕ) [NeZero n] (x : Entry F) (ans : Packing.Choice) : Entry F :=
  raised ex solver n d p N H a b₀ M b₁
    (migrate n d p m₀ N H a b₀ M x ans (receiptAt N H a M x ans)) x.2.2
    (newJ p x ans) (newO p x ans)

def run (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (solve : Book.Solver F) (n d p m₀ N H a b₀ M b₁ : ℕ) [NeZero n] (x : Entry F) : Output F :=
  let ans := scan solve n p N H a b₀ M x
  (ans.1,if ans.1 then success ex solver n d p m₀ N H a b₀ M b₁ x ans else x)

def Charged (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (δ : ℝ) (n d p m₀ N H a b₀ M b₁ k₁ mass₀ j₀ : ℕ) [NeZero n] (x : Entry F)
    (ans : Packing.Choice) :=
  let r := receiptAt N H a M x ans
  Pivot.Ordered N H a b₀ M mass₀ (k₁+2) (Pivot.call x.1.1 N H a M ans.2.2 ans.2.1) r ∧
  fare ex solver δ n d p N H a b₀ M 1 b₁ k₁ (24*k₁+8) mass₀ (j₀+1)
    (migrate n d p m₀ N H a b₀ M x ans r) x.2.2 (newO p x ans)

end NR15.Root.Solo.Direct

