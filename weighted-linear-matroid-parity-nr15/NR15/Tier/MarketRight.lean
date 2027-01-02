import NR15.Tier.MarketLeft

/-! Multiplying the right side uses each part's palette once.
Singleton and stem columns are copied directly. -/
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

namespace Atlas
variable (a : Atlas F)
abbrev handAt (j : ℕ) := Vault.cell a.1 j
abbrev saveAt (j : ℕ) := Vault.saved a.1 j

def part (j : ℕ) := if 0 < pairs (handAt a j) then
  action (handAt a j) (saveAt a j) (m a) (left a) else fun _ _ => 0

def all := tab (fun _ _ => 0) (width a) (part a)
def entry (i k : ℕ) :=
  if Vault.role a.1 k = 2 then all a (boss (Vault.b a.1) k) i (Vault.off a.1 k - 1)
  else if Vault.role a.1 k = 1 then left a i (boss (Vault.b a.1) k)
  else left a i k

def grid := rectangle (m a) (n a) (fun i j => entry a i (src a j))
def output := view a (grid a)
end Atlas

namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

theorem all_at (i : d.J) :
    Atlas.all (d.atlas α β) (key i) =
      action (d.box i) (d.data α β i) (d.black α β) (d.left α β) := by
  have t : key i < Atlas.width (d.atlas α β) := (pivot i).isLt
  rw [Atlas.all,tab_in _ _ t,Atlas.part]
  change (if 0 < pairs (Vault.cell (d.vault α β) (key i)) then
    action (Vault.cell (d.vault α β) (key i)) (Vault.saved (d.vault α β) (key i)) _ _
    else _) = _
  rw [d.boxes,d.saves]
  exact ite_eq_left (d.correct.nonempty d.c i)

theorem acted (i : d.J) (y : d.Y α β i) (e : d.o α β i ≠ y)
    (k : ℕ) (t : k < d.black α β) :
    Atlas.all (d.atlas α β) (key i) k y.val =
      ∑ j : Fin d.n, d.left α β k j.val * d.v α β i y j := by
  have h := d.result α β i
  rw [d.all_at]
  refine (h.compact.action_eq h.length (d.left α β) t y.isLt).trans ?_
  apply Fintype.sum_of_injective _ (d.lift i).injective
  · intro j c
    have r := mt ((d.part i).axis j).mpr c
    rw [d.lift_zero α β i y j r,mul_zero]
  intro l
  have w : (slips (d.data α β i) y.val).1.1 ≠ 0 :=
    mt ((d.read_blank α β i y).trans (d.label_blank α β i y)).mp e
  have b := (d.localize i).site.address l
  change d.left α β k (axisAt _ _) * query _ _ _ _ = _
  rw [b,d.lift_value]
  have z : d.localVector α β i y l = query (d.box i) (d.data α β i) y.val (spot (d.box i) l) :=
    ite_eq_right w
  rw [z]
  rfl

theorem right (u : d.Plain α β) (h : d.present α β u) (k : ℕ) (t : k < d.black α β) :
    Atlas.entry (d.atlas α β) k (d.ref α β u).val =
      ∑ j : Fin d.n, d.left α β k j.val * d.vectors α β u j := by
  have single (j : Fin d.n) :
      (∑ v : Fin d.n, d.left α β k v.val * axis F j v) = d.left α β k j.val := by
    simp [axis,Pi.single_apply]
  rw [Atlas.entry]
  change (if Vault.role (d.vault α β) _ = 2 then _ else
    if Vault.role (d.vault α β) _ = 1 then _ else _) = _
  rw [d.role α β u h]
  rcases u with ((j|i)|⟨i,y⟩)
  · exact (single j).symm
  · exact (congrArg (d.left α β k) (d.boss_slot α β i (d.o α β i))).trans (single (pivot i)).symm
  change Atlas.all (d.atlas α β) (boss (Vault.b (d.vault α β)) (d.slot α β i y).val)
    k (Vault.off (d.vault α β) (d.slot α β i y).val - 1) = _
  rw [d.boss_slot,d.offset,Nat.add_sub_cancel]
  exact d.acted α β i y h k t

theorem rows : d.CorrectRows α β (Atlas.grid (d.atlas α β)) := by
  intro i j t u b
  have p : d.idAt α β i < Atlas.m (d.atlas α β) := b
  have q : d.idAt α β j < Atlas.n (d.atlas α β) := (d.id_bij α β).mapsTo u
  rw [Atlas.grid,rectangle_in _ p q,d.reverse_id α β j u]
  exact (d.right α β j u _ b).trans (d.table_entry α β i j t b)

theorem port :
    Port.Stored (d.matrix α β) d.singles (d.o α β) (d.rank α β) (d.tone α β) (d.idAt α β)
      (Atlas.output (d.atlas α β)) :=
  d.stored α β (d.rows α β)

end Desk
end NR15.Tier.Market
