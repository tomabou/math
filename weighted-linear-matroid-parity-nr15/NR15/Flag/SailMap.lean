import NR15.Flag.Sail
import NR15.Flag.FoamStock
import NR15.Flag.RampRota
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sail
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
open Ridge

variable {M : Fold.Panel F} {z : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y : Fin N → Fin N → F} {b : ℕ}

local notation "work₀" => (Prod.mk (Ridge.index x) q.val)


/-- Numerical rank index, birth stamps, selected hubs and stable leg names. -/
abbrev Chart (F : Type) := Ridge.Data F × Mem ℕ × Mem ℕ × Epoch.Codes
def alloc (u : Chart F) (j : ℕ) :=
  Zone.base u.2.2.2.1 (u.2.1 j) (u.1.1.2 j)
def predecessor (u : Chart F) (j : ℕ) :=
  let m := u.1.2.1 j - 1
  let i := u.1.2.2.2 j (m-1)
  if m = 0 then 0 else Zone.mark u.2.2.2.1 (alloc u i)+(white u.1 i).toNat
def dispatch (u : Chart F) (j : ℕ) : Wharf.Route :=
  (u.2.2.2,alloc u j,u.2.2.1 j,predecessor u j)
def ship (M : Fold.Panel F) (u : Chart F) (z : Mem Card) (j : ℕ) : Wharf.Form F :=
  (((M,j),Wharf.beginAt (dispatch u j),z),dispatch u j)
def heading (code : Epoch.Codes) (p : Level.Sound N x)
    (t : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N) (q : Fold.Slot x) : Wharf.Route :=
  (code,address code.1 p t q,(pick q).val,previous code.1 p t q)
def sailing (M : Fold.Panel F) (z : Mem Card)
    (w : Wharf.Route) (q : Fold.Slot x) : Wharf.Form F :=
  (((M,q.val),Wharf.beginAt w,z),w)

variable (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
local notation "chart₀" => (((Ridge.index x),σ,τ,code) : Chart F)

include stamp
theorem at_address (p : Level.Sound N x) (q : Fold.Slot x) :
    alloc chart₀ q.val = address code.1 p t₀ q := by
  change Zone.base _ (σ _) ((Ridge.index x).1.2 _) = _
  rw [stamp,index_level p]
  rfl
theorem at_previous (p : Level.Sound N x) (q : Fold.Slot x) :
    predecessor chart₀ q.val = previous code.1 p t₀ q := by
  simp only [predecessor,index_len p,Nat.add_sub_cancel,previous]
  split
  · rfl
  rw [Ridge.read (show pos p q-1 ≤ pos p q from Nat.sub_le _ _)]
  change Zone.mark code.1 (alloc chart₀ _) + (white _ _).toNat = _
  rw [at_address stamp p,tint,finalPin]
  congr 1
  unfold late Ridge.width
  split <;> rename_i h <;> simp [h]

include focus
theorem dispatch_at (p : Level.Sound N x) (q : Fold.Slot x) :
    dispatch chart₀ q.val = heading code p t₀ pick q := by
  simp only [dispatch,heading,at_address stamp p,at_previous stamp p,focus]
theorem ship_at (p : Level.Sound N x) (q : Fold.Slot x) (M : Fold.Panel F) (z : Mem Card) :
    ship M chart₀ z q.val = sailing M z (heading code p t₀ pick q) q := by
  rw [ship,dispatch_at stamp focus p];rfl

end NR15.Flag.Aux.Sail
