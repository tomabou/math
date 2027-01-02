import NR15.Tier.MarketTone
/-! Numeric sort, stem, and rank. Mandatory stems are located by
scattering the zero-cardinality slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Root
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

abbrev Atlas (F : Type) := Vault F × Tape
abbrev Meta := Mem ℕ × Mem ℕ × Mem ℕ
namespace Atlas
variable (a : Atlas F)
abbrev n := Tape.size a.2
abbrev m := Tape.dark a.2
abbrev src := Tape.src a.2

def roots : Mem ℕ :=
  plant 0 (Vault.n a.1) (fun k => decide (Vault.role a.1 k = 1))
    (boss (Vault.b a.1)) (Tape.loc a.2)

def address (v : Mem ℕ) (k : ℕ) :=
  if Vault.role a.1 (src a k) = 2 then v (boss (Vault.b a.1) (src a k)) else k

def metadata : Meta :=
  (tab 0 (n a) (fun k => Vault.role a.1 (src a k)),tab 0 (n a) (address a (roots a)),
   tab 0 (n a) (fun k => Vault.grade a.1 (src a k)))

def view (G : Grid F) : Port.View F := ((n a,m a),G,metadata a)
end Atlas

namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

def atlas : Atlas F := (d.vault α β,d.route α β)

theorem slot_role (i : d.J) (y : d.Y α β i) :
    Vault.role (d.vault α β) (d.slot α β i y).val = (if d.o α β i = y then 1 else 2) := by
  rw [Vault.role,d.offset,ite_eq_right (Nat.succ_ne_zero _),d.cost_slot]
  simp only [d.read_blank,d.label_blank]

theorem role (u : d.Plain α β) (h : d.present α β u) :
    Vault.role (d.vault α β) (d.ref α β u).val = Port.sort u := by
  rcases u with ((k|i)|⟨i,y⟩)
  · exact ite_eq_left (d.absent α β k (d.private_axis k h))
  · exact (d.slot_role α β i _).trans (ite_eq_left rfl)
  exact (d.slot_role α β i y).trans (ite_eq_right h)

theorem grade (u : d.Plain α β) (h : d.present α β u) :
    Vault.grade (d.vault α β) (d.ref α β u).val = Port.price (d.rank α β) u := by
  have a (i : d.J) (y : d.Y α β i) :
      Vault.grade (d.vault α β) (d.slot α β i y).val = (d.labels α β i y).card := by
    rw [Vault.grade,d.offset,ite_eq_right (Nat.succ_ne_zero _),d.cost_slot,d.read_card]
  rcases u with ((k|i)|⟨i,y⟩)
  · exact ite_eq_left (d.absent α β k (d.private_axis k h))
  · refine (a i (d.o α β i)).trans ?_
    rw [(d.label_blank α β i _).mpr rfl,card_empty]
    rfl
  exact a i y

theorem root (i : d.J) : Atlas.roots (d.atlas α β) (key i) = d.idAt α β (.inl (.inr i)) := by
  apply plant_at
  · exact ⟨_,(d.slot α β i (d.o α β i)).isLt,decide_eq_true
      ((d.slot_role α β i (d.o α β i)).trans (ite_eq_left rfl)),d.boss_slot α β _ _⟩
  intro j l t e
  let k : Fin d.n := ⟨j,l⟩
  obtain ⟨y,z⟩ := (d.slots α β i k).mpr ((d.boss_iff α β i k).mp e)
  have u : Vault.role (d.vault α β) (d.slot α β i y).val = 1 :=
    congrArg (fun j => Vault.role (d.vault α β) (Fin.val j)) z |>.trans (of_decide_eq_true t)
  rw [d.slot_role] at u
  have w : d.o α β i = y := by split at u <;> first | assumption | contradiction
  subst y
  exact congrArg (d.loc α β) z.symm

theorem reverse_id (u : d.Plain α β) (h : d.present α β u) :
    Atlas.src (d.atlas α β) (d.idAt α β u) = (d.ref α β u).val :=
  (d.numbered α β _ ((d.back α β _ h).1)).2.1

theorem owning (u : d.Plain α β) (h : d.present α β u) :
    Atlas.address (d.atlas α β) (Atlas.roots (d.atlas α β)) (d.idAt α β u) =
      d.idAt α β (Port.stem u) := by
  rw [Atlas.address,d.reverse_id α β u h]
  change (if Vault.role (d.vault α β) _ = 2 then
    Atlas.roots (d.atlas α β) (boss (Vault.b (d.vault α β)) _) else _) = _
  rw [d.role α β u h]
  rcases u with ((k|i)|⟨i,y⟩)
  · rfl
  · rfl
  exact (congrArg (Atlas.roots (d.atlas α β)) (d.boss_slot α β i y)).trans (d.root α β i)

end Desk
end NR15.Tier.Market
