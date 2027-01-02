import NR15.Tier.MarketTape
import NR15.Tier.MarketPoint
/-! Forward and reverse maps between physical axes and packed
column numbers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

namespace Vault
variable (e : Vault F)
def accepted (u : Mem Bool) :=
  tab false (n e) (fun k => u k || decide (off e k ≠ 0))
def dyes := tab false (n e) (dye e)
def route (u : Mem Bool) := Tape.build (n e) (accepted e u) (dyes e)
end Vault

namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)
abbrev units := solo d.t.rows d.x
abbrev allowed := Vault.accepted (d.vault α β) d.units
abbrev route := Vault.route (d.vault α β) d.units
abbrev size := Tape.size (d.route α β)
abbrev black := Tape.dark (d.route α β)
abbrev loc (i : Fin d.n) := Tape.loc (d.route α β) i.val
abbrev original := Tape.src (d.route α β)
def domain : Set (Fin d.n) :=
  {k | k ∈ d.singles ∨ d.R.ofAxis k ∈ others d.R d.f}

theorem room : d.black α β ≤ d.size α β := Nat.le_add_right _ _
theorem small : d.size α β ≤ d.n := Tape.bound _ _ _

theorem accepted (k : Fin d.n) :
    d.allowed α β k.val = true ↔ k ∈ d.domain := by
  rw [allowed,Vault.accepted,tab_in _ _ (show k.val < Vault.n (d.vault α β) from k.isLt),
    Bool.or_eq_true,decide_eq_true_eq]
  refine or_congr (d.singles_iff k) ?_
  constructor
  · exact fun m => by_contra fun h => m (d.absent α β k h)
  intro h
  obtain ⟨⟨i,y⟩,rfl⟩ := (d.codes α β k).mpr h
  exact ne_of_eq_of_ne (d.offset α β i y) (Nat.succ_ne_zero _)

theorem shade (k : Fin d.n) : Vault.dyes (d.vault α β) k.val = d.ink α β k :=
  (tab_in false (Vault.dye (d.vault α β)) k.isLt).trans (d.dye α β k)

theorem numbered (k : Fin d.n) (m : k ∈ d.domain) :
    d.loc α β k < d.size α β ∧ d.original α β (d.loc α β k) = k.val ∧
    (d.loc α β k < d.black α β ↔ d.ink α β k = true) :=
  let a := Tape.forward d.n (d.allowed α β) (Vault.dyes (d.vault α β))
    k.val k.isLt ((d.accepted α β k).mpr m)
  ⟨a.1,a.2.1,a.2.2.trans (by rw [d.shade])⟩

theorem reads (j : ℕ) (l : j < d.size α β) :
    ∃ k ∈ d.domain, d.loc α β k = j ∧ d.original α β j = k.val := by
  obtain ⟨a,b,e⟩ := Tape.backward d.n (d.allowed α β) (Vault.dyes (d.vault α β)) j l
  exact ⟨⟨_,a⟩,(d.accepted α β _).mp b,e,rfl⟩

theorem mapped : Set.BijOn (d.loc α β) d.domain {i | i < d.size α β} := by
  refine ⟨fun _ t => (d.numbered α β _ t).1,?_,?_⟩
  · intro i t j u h
    exact Fin.ext (((d.numbered α β i t).2.1.symm.trans (congrArg (d.original α β) h)).trans
      (d.numbered α β j u).2.1)
  intro j l
  obtain ⟨k,t,r,_⟩ := d.reads α β j l
  exact ⟨k,t,r⟩

theorem shallow : d.black α β ≤ Digit.height d.x := by
  choose k m e _ using fun j : Fin (d.black α β) =>
    d.reads α β j.val (j.isLt.trans_le (d.room α β))
  have inj : Function.Injective k := by
    intro i j b
    exact Fin.ext (((e i).symm.trans (congrArg (d.loc α β) b)).trans (e j))
  refine d.ceiling α β ⟨k,inj⟩ ?_
  intro i
  exact (d.numbered α β (k i) (m i)).2.2.mp ((e i).trans_lt i.isLt)

theorem slot_in (i : d.J) (y : d.Y α β i) : d.slot α β i y ∈ d.domain :=
  .inr ((d.codes α β _).mp ⟨⟨i,y⟩,rfl⟩)

end Desk
end NR15.Tier.Market
