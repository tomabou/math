import NR15.Flag.OrderedReady

/-! From local corrected columns to a physical parent box.
The blank entry is stored at vector zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

variable {m : ↥T} {i : Pick seed m} {a b : SideChoice seed m}

open Module
variable {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} [Fintype H]
  (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))

variable (sound : Sound Q R stem) (acct : Account Q R pay own)
    (sub : T ⊆ R) (step : Step Q T P M j)
    {L : (N → F) →ₗ[F] (N → F)} {x : (∀ i,U i) → N → F}
    (raw : Raw j seed (matrix M stem seed v) (sheet A d stem seed v) L (ordered r seed m))

local notation "Chosen" =>
  greedy F (matrix M stem seed v) (ordered r seed m)
local notation "Trial" => sheet A d stem seed v
local notation "Score" => ordered r seed m

include child sound acct sub step raw in
theorem build (copy : ∀ i ∈ greedy F Trial Score,
      Leads (before F Trial Score i) (Trial i) (x i)) :
    ∃ i : ↥Chosen, i.val = seed ∧
      Box P j i (fun k : ↥Chosen => if k.val = seed then 0 else L (x k.val))
        (sum group ∘ Subtype.val) (reverse (Score ∘ Subtype.val)) := by
  have cert := raw.copy copy
  let order := reverse (Score ∘ (Subtype.val : ↥Chosen → _))
  have normalized (i : ↥Chosen) (e : i.val = seed) :
      (Raw.display j L seed x ∘ Subtype.val) i = 1 := by
    rw [Function.comp_apply,Raw.display,ite_eq_left e]
  have conv : (fun k : ↥Chosen => response (coord F j)
      ((Raw.display j L seed x ∘ Subtype.val) k)) =
      (fun k : ↥Chosen => if k.val = seed then 0 else L (x k.val)) :=
    funext fun k => raw.read_display copy k.prop
  obtain ⟨i,e,u⟩ := join child sound acct sub step (fun _ _ p n => earlier p n)
    (ordered_inj (child m).order) cert normalized
    (order:=order) (fun _ _ => reverse_lt)
  rw [conv] at u
  exact ⟨i,e,u⟩

end NR15.Flag.Ordered
