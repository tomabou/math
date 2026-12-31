import NR53.RapidSource

/-! An input-dependent charge for the direct reader, capped by the former raw charge on every depot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Packing
variable {d₀ : IndexStack F} {I : Type*} {σ δ : ℝ}

def tickets (z : Depot F) :=
  min (initialArchive z).1
    (max (Reduce.pack z.1.1.1.1.1 (initialArchive z)).1
      (Collect.Rapid.units z.1.1.1.1.1 (unroll z)))

theorem tickets_le (z : Depot F) : tickets z ≤ (initialArchive z).1 := min_le_left _ _

theorem ticket_pack (z : Depot F) :
    (Reduce.pack z.1.1.1.1.1 (initialArchive z)).1 ≤ tickets z :=
  le_min (Reduce.count _ _) (le_max_left _ _)

def quick (z : Depot F) := Collect.Rapid.extract (unroll z)

theorem ticket_value (a : runsReady z) :
    tickets z = Collect.Rapid.units z.1.1.1.1.1 (unroll z) := by
  let n := z.1.1.1.1.1
  let w := unroll z
  have g : Collect.Rapid.Good n w := a
  have v : Collect.Rapid.units n w ≤ (initialArchive z).1 := by
    rw [show (initialArchive z).1 = Collect.mass n w from g.count]
    exact min_le_left _ _
  have e : (Reduce.pack n (initialArchive z)).1 ≤ Collect.Rapid.units n w := by
    rw [show Reduce.pack n (initialArchive z) = Reduce.pack n (quick z) from g.same.symm]
    refine (Reduce.count _ _).trans ?_
    exact (g.cost (Roll.depth w+1) (Collect.start w)).1.trans (zero_add _).le
  exact (congrArg (min (initialArchive z).1) (max_eq_right e)).trans (min_eq_right v)

theorem quick_length (a : runsReady z) : (quick z).1 ≤ tickets z := by
  rw [ticket_value a]
  exact ((show Collect.Rapid.Good _ _ from a).cost (Roll.depth (unroll z)+1)
    (Collect.start (unroll z))).1.trans (zero_add _).le

end NR53.Branched
