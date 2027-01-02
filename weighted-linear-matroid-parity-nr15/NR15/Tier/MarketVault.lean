import NR15.Tier.MarketGrade
import NR15.Tier.MarketReverse
/-! A single global directory gives random access to coordinates
of the transformed basis. Only black rows will be materialized. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

abbrev Vault (F : Type) := (ℕ × ℕ) × Book F × Census × Mem ℕ × Mem (Saved F)
namespace Vault
variable (e : Vault F)
abbrev n := e.1.1
abbrev m := e.1.2
abbrev b := e.2.1
abbrev c := e.2.2.1
abbrev off := e.2.2.2.1
abbrev saved := e.2.2.2.2
abbrev cell (j : ℕ) := packets (b e) (c e) j

def cost (k : ℕ) := (slips (saved e (boss (b e) k)) (off e k - 1)).1
def grade (k : ℕ) := if off e k = 0 then 0 else (cost e k).1
def role (k : ℕ) := if off e k = 0 then 0 else if (cost e k).1 = 0 then 1 else 2

def point (k j : ℕ) :=
  if off e k = 0 then (if j = k then (1:F) else 0)
  else if boss (b e) j = boss (b e) k then
    column (cell e (boss (b e) k)) (saved e (boss (b e) k)) (off e k - 1) (off e j - 1)
  else 0

def dye (k : ℕ) := flagged (m e) (fun j => decide (point e k j ≠ 0))

end Vault

namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

def atKey (j : ℕ) : Saved F :=
  if h : ∃ i : d.J, key i = j then d.data α β h.choose else Deal.seed

def vault : Vault F :=
  ((d.n,Digit.height d.x),d.book,census d.t.pairs d.book,reverse d.t.pairs d.book,
    tab Deal.seed d.n (d.atKey α β))

theorem physical : Digit.width d.x = d.n := d.q.filed.length

theorem tall : Digit.height d.x ≤ d.n := by
  obtain ⟨n,τ,C,s,q,v,_⟩ := d.opened.full.shared
  obtain ⟨C',side,_,_,k⟩ := v.form
  have l : n = d.n := q.filed.length.symm.trans d.physical
  have b : Fintype.card {j // side j = true} ≤ n :=
    (Fintype.card_le_of_injective (fun i : {j // side j = true} => i.val)
      Subtype.val_injective).trans_eq (Fintype.card_fin n)
  exact (k.ge.trans b).trans_eq l

theorem at_key (i : d.J) : d.atKey α β (key i) = d.data α β i := by
  have b : ∃ k : d.J, key k = key i := ⟨i,rfl⟩
  rw [atKey,dite_eq_left b,key_inj b.choose_spec]

theorem boxes (i : d.J) : Vault.cell (d.vault α β) (key i) = d.box i :=
  packets_eq d.t.pairs d.book (key i)

theorem saves (i : d.J) : Vault.saved (d.vault α β) (key i) = d.data α β i :=
  (tab_in Deal.seed (d.atKey α β) (pivot i).isLt).trans (d.at_key α β i)

theorem offset (i : d.J) (y : d.Y α β i) :
    Vault.off (d.vault α β) (d.slot α β i y).val = y.val+1 :=
  (reverse_link d.book d.correct.names (key i) (d.place α β i y)).trans
    (congrArg Nat.succ (d.place_eq α β i y))

theorem absent (k : Fin d.n) (h : d.R.ofAxis k ∉ others d.R d.f) :
    Vault.off (d.vault α β) k.val = 0 :=
  reverse_miss d.book d.correct.names k (mt (d.q.real_part d.c k).mp h)

theorem boss_slot (i : d.J) (y : d.Y α β i) :
    boss (Vault.b (d.vault α β)) (d.slot α β i y).val = key i :=
  (d.correct.raw_boss d.c _).trans (congrArg (fun h => (d.R.hub h).val) (d.tag α β i y))

theorem boss_iff (i : d.J) (j : Fin d.n) :
    boss (Vault.b (d.vault α β)) j.val = key i ↔ d.R.ofAxis j = i.val := by
  change boss d.book j.val = _ ↔ _
  rw [d.correct.raw_boss d.c]
  constructor
  · intro h
    have y : d.R.hub (d.R.ofAxis j) = d.R.hub i.val := Fin.ext h
    simpa only [d.R.own] using congrArg d.R.ofAxis y
  exact fun e => congrArg (fun h => (d.R.hub h).val) e

theorem cost_slot (i : d.J) (y : d.Y α β i) :
    Vault.cost (d.vault α β) (d.slot α β i y).val = (slips (d.data α β i) y.val).1 := by
  rw [Vault.cost,d.boss_slot,d.saves,d.offset,Nat.add_sub_cancel]

end Desk
end NR15.Tier.Market
