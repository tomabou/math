import NR15.Root.StockInitial
import NR15.Root.StockBound
import NR15.Root.VaultClear

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable (w : Setup M W o rank γ id v)
include w

theorem Setup.reflex (u : x ∈ Board.stock rank o o W) :
    mirror (total v) (mirror (total v) (slot v id x)) = slot v id x := by
  have z := w.foot u
  rcases x with i | i
  · change id i < total v at z
    simp [slot,Vault.mirror,z]
  change id (.inr i) < total v at z
  simp [slot,Vault.mirror,z]

theorem Setup.mirror_iff (u : x ∈ Board.stock rank o o W) (z : y ∈ Board.stock rank o o W) :
    slot v id y = mirror (total v) (slot v id x) ↔
      slot v id x = mirror (total v) (slot v id y) := by
  constructor
  · intro p; rw [p,w.reflex u]
  intro p; rw [p,w.reflex z]

theorem Setup.mirror_plug (u : plug I b i ∈ Board.stock rank o o W)
    (z : x ∈ Board.stock rank o o W) :
    slot v id x = mirror (total v) (slot v id (plug I b i)) ↔ x = tip I b i := by
  have y : tip I b i ∈ Board.stock rank o o W := by
    simpa [Current,Later,plug,tip] using u
  have eq : mirror (total v) (slot v id (plug I b i)) = slot v id (tip I b i) := by
    simp [slot_plug,slot_tip,Vault.mirror]
  rw [eq]
  exact ⟨fun h => w.inj z y h,by rintro rfl; rfl⟩

theorem Setup.not_plug (u : plug I b i ∈ world rank o a (W \ U))
    (z : x ∈ world rank o a (W \ U)) :
    slot v id x ≠ mirror (total v) (slot v id (plug I b i)) := by
  have h := (w.stock a U)
  intro p
  have e := (w.mirror_plug (h (world_sub u)) (h (world_sub z))).mp p
  have r : b i = a i := (show o i ≠ a i ∧ b i = a i from in_world.mp u).2
  have m : rank i (a i) < rank i (b i) := at_tip.mp (world_sub (e ▸ z))
  exact m.ne (congrArg _ r.symm)

theorem Setup.no_mirror (u : x ∈ world rank o a (W \ U))
    (z : y ∈ world rank o a (W \ U)) :
    slot v id y ≠ mirror (total v) (slot v id x) := by
  have p := w.stock a U (world_sub u)
  have q := w.stock a U (world_sub z)
  rcases x with x|⟨i,t⟩
  · rcases y with y|⟨i,t⟩
    · have r : id x < total v := w.foot p
      have s : id y < total v := w.foot q
      change id y ≠ mirror (total v) (id x)
      rw [Vault.mirror,ite_eq_left r]
      omega
    rw [ne_eq,w.mirror_iff p q]
    have e : (Sum.inr ⟨i,t⟩ : Axis I Y) = plug I (Function.update a i t) i := by
      simp [plug]
    rw [e] at z ⊢
    exact w.not_plug z u
  have e : (Sum.inr ⟨i,t⟩ : Axis I Y) = plug I (Function.update a i t) i := by
    simp [plug]
  rw [e] at u ⊢
  exact w.not_plug u z

end NR15.Root.Board
