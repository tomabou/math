import NR15.Flag.OrderedCrownFree
import NR15.Flag.OrderedShort

/-! Bound the short side of the final solver and the table gather. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Crown
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Q : H → Tagged F (Fin N) L} {x : Cabinet F}

variable {d : H → Ledger F N L} {X : ∀ i, Fin (d i).n → Fin N → F}
    (stack : Stacked R x P) (valid : Valid d R x Q)
    (display : ∀ i, Shadow.Shows R (evalAt N x.1.1.1.2) (Front.paint N x.1.1) i (d i) (X i))
local notation "salary" => evalAt N (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "tintAt" => Front.paint N (Prod.fst (Prod.fst x))

variable [Fintype H] [DecidableEq H] [Fintype U]
  (c : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2)
    (Front.piles N x) P Set.univ Q)
include valid c

open DNS.Spine
theorem black :
    #(dark (ink d R tintAt) univ) ≤ x.1.1.1.1.1.2 := by
  let m := x.1.1.1.1.1.2
  let Z := {i : Fin N | i.val < m}
  refine (card_le_card ?_).trans ((rows_count (free valid c) Z).trans ?_)
  · intro i u
    have t := of_decide_eq_true (show decide (tone d R tintAt i = 1) = true from
      (mem_filter.mp u).2)
    apply mem_filter.mpr
    refine ⟨mem_univ _,zone_iff.mpr fun j v => ?_⟩
    have p := (hue valid i j v).trans t
    simpa [Front.paint,Hubs.side,m,Z] using p
  · let u := univ.filter fun i : Fin N => i ∈ Z
    let f := fun i : ↥u => (⟨i.val.val,(mem_filter.mp i.prop).2⟩ : Fin m)
    have b : Function.Injective f := fun i j e =>
      Subtype.ext (Fin.ext (show (f i).val = (f j).val from congrArg Fin.val e))
    have y := Fintype.card_le_of_injective f b
    rw [Fintype.card_coe,Fintype.card_fin] at y
    unfold Ordered.count
    convert y using 2
    congr 1
end NR15.Flag.Ordered.Crown
