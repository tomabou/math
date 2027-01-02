import NR15.Flag.RefitScatterPaid
import NR15.Flag.RefitDuplex
import NR15.Root.MdTray
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Front NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched NR53.Branched.Refill NR53.Branched.Rescan.Period NR53.Branched.Rounds
open NR53.Phys NR53.Phys.Bands NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR15.Root Finset
open NR53.Repair.Actual.Middle.Veil NR53.Repair.Actual.Middle.Veil.Release
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d N H M g : ℕ}
    {x : Cabinet F} {δ : ℝ} {ι : Type*}
    {n₀ d₀ N₀ H₀ M₀ g₀ : ι → ℕ} {y : ι → Cabinet F}

open NR15.Watch NR53.Repair.Actual.Middle.Veil.Prefixes NR15.Run
variable {z : Cabinet F} {a : Top F} {V : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
variable {z₀ : ι → Cabinet F} {a₀ : ι → Top F} {V₀ : ι → Grid F}
    {names₀ : ι → Mem ℕ} {virtual₀ : ι → Mem Bool}

def limits (n M : ℕ) (z : Cabinet F) : Mem ℕ :=
  tab 0 n fun i => (z.2 i).2.1 - (2*(M*M)+3)

theorem measured (M : ℕ) (z : Cabinet F) (i : Fin n) :
    limits n M z i.val = Prefixes.limit z (M*M) i := tab_in _ _ i.isLt

def alter (n d H M : ℕ) (a : Top F) (x z : Cabinet F) (V : Grid F) :=
  exchange n H (4*M) (Retie.lit n d) a (report n d x) (limits n M z)
    (Observed.stack n x).2.1 V

abbrev Slab (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × (Top F × Grid F) ×
  (Cabinet F × Cabinet F) × Mem ℕ × Mem Bool

def slab (n d H M : ℕ) (a : Top F) (x z : Cabinet F)
    (V : Grid F) (names : Mem ℕ) (virtual : Mem Bool) : Slab F :=
  (((n,d),H,M),(a,V),(Uncut.thin x,z),names,virtual)

abbrev Return (F : Type) := Pivot.Scroller F × Map F
def result (n d H M : ℕ) (a : Top F) (x z : Cabinet F)
    (V : Grid F) (names : Mem ℕ) (virtual : Mem Bool) : Return F :=
  let l := statement n d x
  let s : Mid.Shelf F := ((((n,Retie.lit n d,alter n d H M a x z V),l.2),l.1.1.1),names,virtual)
  ((s,l.1.1.2),l.1.2)

theorem result_eq (W : Grid F) :
    result n d H M a x z V names virtual =
      (Pivot.wheel (sheets n d x W names virtual) (alter n d H M a x z V)
        (report n d x).2.1 (report n d x).2.2,(Observed.stack n x).2.1) := rfl

def expense (δ : ℝ) (N H M : ℕ) := bill δ N H M + price δ N H (4*M)

def Allowed (n d N H M g : ℕ) (a : Top F) (x z : Cabinet F) :=
  ∃ (_ : NeZero n), Scatter n d N H M g x ∧
    Fit n N H (4*M) (Retie.lit n d) a (report n d x) (limits n M z)

theorem cost (e : 0 < δ) (b : Allowed n d N H M g a x z) :
    bill δ N H M ≤ expense δ N H M ∧ price δ N H (4*M) ≤ expense δ N H M ∧
    1 ≤ expense δ N H M ∧ n ≤ expense δ N H M := by
  obtain ⟨_,w,u⟩ := b
  have h := w.local_time e
  have g := w.size.one.trans h
  have v : bill δ N H M ≤ expense δ N H M :=
    le_add_of_nonneg_right (add_nonneg (zero_le_one.trans (setup_one ..))
      (zero_le_one.trans (u.1.bounds.costly e.le).1))
  exact ⟨v,le_add_of_nonneg_left (zero_le_one.trans g),g.trans v,(w.size.linear.trans h).trans v⟩

end NR15.Flag.Refit
