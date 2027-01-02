import NR15.Flag.AuxSide

/-! Static hypotheses on one retained white layer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)


namespace Ivory
open NR15.Flag.Ordered.Pale

structure Sane (d : ChildrenAt z k → Ledger F N L) (u : ChildrenAt z k)
    (π : ChildrenAt z k → ℕ) (n : ℕ) : Prop where
  main : z.hubs.hub u.val = R.hub k
  plain : ∀ i : ChildrenAt z k, i ≠ u → ∀ j, z.hubs.ofAxis j = i.val → s j = -1
  tiny : ∀ i, i ≠ u → (d i).n = 1
  inj : Function.Injective π
  low : ∀ i, π u ≤ π i
  size : n ≤ #(Ledger.arms R k)

variable {π : ChildrenAt z k → ℕ} {n : ℕ}
    (l : Sane d u π n)
    (same : ∀ i, Cloned σ (d i) (d' (I i)))

include a₀ in
theorem arms : #(Ledger.arms R k) ≤ #(Ledger.arms R' k') := by
  have w (i : Fin N) (m : i ∈ Ledger.arms R k) : i ∈ grove R k ∧ i ≠ R.hub k :=
    Pale.arms_mem.mp m
  apply Finset.card_le_card_of_injOn σ
  · intro i m
    exact Pale.arms_mem.mpr ⟨a₀.maps i (w i m).1,fun h => (w i m).2
      (a₀.inj (w i m).1 (R.own _) (h.trans a₀.pair.pin))⟩
  intro i m j n
  exact a₀.inj (w i m).1 (w j n).1

include l
include same a₀ in
theorem Sane.transport : Sane d' (I u) (π ∘ I.symm) n := by
  refine ⟨(a₀.heads u).trans ((congrArg σ l.main).trans a₀.pair.pin.symm),
    a₀.white l.plain,?_,l.inj.comp I.symm.injective,?_,l.size.trans (arms a₀)⟩
  · intro i h
    obtain ⟨i,rfl⟩ := I.surjective i
    exact (same i).width.symm.trans (l.tiny _ (fun e => h (congrArg I e)))
  intro i
  simpa only [Function.comp_apply,I.symm_apply_apply] using l.low (I.symm i)

include r in
theorem Sane.post (w : Agenda d u π n) : AtCell x Y s g (R.hub k) w.result := by
  have m := r.calendar
  have b := w.good m.data m.active m.calendar m.safe r.here r.good r.ranks l.main
    l.plain r.binary (Shift.side_unique l.tiny) l.inj l.low l.size
  exact Calendar.post r.own r.sums m.slice m.now
    (Calendar.panel m.data m.active z m.calendar) r.positive.le b.1 b.2

end Ivory
end NR15.Flag.Aux

