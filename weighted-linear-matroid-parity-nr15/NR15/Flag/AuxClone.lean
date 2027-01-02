import NR15.Flag.AuxIssued

/-! Equality of the ordered columns, independently of the local
types of tags. Column prices are recovered from support. -/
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



structure Cloned (σ : Fin N → Fin M) (c : Ledger F N L) (c' : Ledger F M L') : Prop where
  width : c.n = c'.n
  atIdx : ∀ (i : Fin c.n) (j : Fin c'.n), i.val = j.val → c'.column j = send F σ (c.column i)

variable {c : Ledger F N L} {c' : Ledger F M L'}
    {u : ↥(NR15.Flag.Ordered.TF.Children z k)}
    {u' : ↥(NR15.Flag.Ordered.TF.Children z' k')}
    {I : ↥(NR15.Flag.Ordered.TF.Children z k) ≃ ↥(NR15.Flag.Ordered.TF.Children z' k')}
    (same : ∀ i, Cloned σ (d i) (d' (I i)))

def translate (a : Cloned σ c c') : c.Slot ≃ c'.Slot :=
  Equiv.optionCongr (finCongr a.width)

def reindex (same : ∀ i, Cloned σ (d i) (d' (I i))) : Cells d ≃ Cells d' :=
  Equiv.sigmaCongr I (fun i => translate (same i))

include same in
theorem hub_zero : reindex same (hubCell d u) = hubCell d' (I u) := rfl

include same in
theorem post_reindex : NR15.Root.Flag.M1.Align (reindex same) (post d') (post d) :=
  fun _ => rfl

include same in
theorem order_reindex (i : Cells d) : order d' (reindex same i) = order d i := by
  rcases i with ⟨u,_|j⟩
  · rfl
  change (d' (I u)).n - j.val = (d u).n - j.val
  exact congrArg (fun x => x-j.val) (same u).width.symm

include same in
theorem congruent (heads : ∀ i, z'.hubs.hub (I i).val = σ (z.hubs.hub i.val)) :
    Congruent d d' (reindex same) σ := by
  refine ⟨post_reindex same,?_⟩
  rintro ⟨i,_|j⟩
  · change axis F (z'.hubs.hub (I i).val) = send F σ (axis F (z.hubs.hub i.val))
    rw [heads,send_axis]
  exact (same i).atIdx j (finCongr (same i).width j) rfl

end NR15.Flag.Aux
