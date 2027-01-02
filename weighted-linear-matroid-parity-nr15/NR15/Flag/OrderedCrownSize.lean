import NR15.Flag.OrderedCrownRead

/-! The array for the last trial uses exactly one name per axis. -/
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

theorem at_owner (k : H) :
    Fintype.card (d k).Slot = #({i : Fin N | R.ofAxis i = k} : Finset (Fin N)) := by
  have u : R.hub k ∉ Ledger.arms R k := by simp [Ledger.arms]
  have z : insert (R.hub k) (Ledger.arms R k) =
      ({i : Fin N | R.ofAxis i = k} : Finset (Fin N)) := by
    ext i
    simp only [mem_insert,Ledger.arms,mem_filter,mem_univ,true_and]
    by_cases h : i = R.hub k
    · simp [h,R.own]
    simp [h]
  rw [← z,card_insert_of_notMem u]
  unfold Ledger.Slot
  rw [Fintype.card_option,Fintype.card_fin]
  exact congrArg Nat.succ
    (Ledger.length (c.data.saved.shape c.data.odd) c.labels.1.forgetful (valid k).1)

theorem size : Fintype.card (Cells d) = N := by
  simp only [Cells,Fintype.card_sigma,at_owner valid c]
  simpa using sum_fiberwise_of_maps_to (t:=univ) (s:=univ)
    (fun i _ => mem_univ (R.ofAxis i)) (fun _ => (1:ℕ))
end NR15.Flag.Ordered.Crown
