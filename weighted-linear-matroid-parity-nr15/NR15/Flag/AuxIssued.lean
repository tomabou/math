import NR15.Flag.AuxMemo
import NR15.Flag.RelayFinish

/-! A surviving receipt is just a solver answer and two scalar
bounds. New witnesses (including the order certificate) can be
obtained for the same numerical answer without running the solver. -/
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



open NR15.Root.Flag

def ReceiptAt (J : Relay.Solver F)
    (d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L)
    (u : ↥(NR15.Flag.Ordered.TF.Children z k)) (j : Cells d → ℕ)
    (n : ℕ) (v : NR15.Root.Loom.Package F) :=
  ∃ x : NR15.Root.TF.Request F, Represents d u j x ∧ x.2.1 = n ∧ ∃ t, J.Runs x v t

variable {u : ↥(NR15.Flag.Ordered.TF.Children z k)}
    {u' : ↥(NR15.Flag.Ordered.TF.Children z' k')}
    {j : Cells d → ℕ} {j' : Cells d' → ℕ}
    {J : Relay.Solver F} {n : ℕ} {v : NR15.Root.Loom.Package F}

theorem ReceiptAt.replay (a : ReceiptAt J d u j n v)
    (r : Replay d d' e σ) (l : Paired z k z' k' σ)
    (sides : ∀ i, coords d i ∈ zone F (grove R k))
    (w : Work d) (w' : Work d')
    (ren : ∀ i, j' (e i) = j i)
    (pivot : e (hubCell d u) = hubCell d' u') :
    ReceiptAt J d' u' j' n v := by
  obtain ⟨x,p,f,b⟩ := a
  exact ⟨x,r.represents l sides w w' ren p pivot,f,b⟩

theorem ReceiptAt.accepted [Fintype U] (a : ReceiptAt J d u j n v)
    (ok : NR15.Root.TF.Sound F J)
    (t : Release x A τ f pay Y g T z q) (m : k ∈ T)
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    (sz : 2 ≤ Fintype.card (Cells d) - 1)
    {B : ℕ} (le : Fintype.card (Cells d) ≤ B) :
    ∃ w b, NR15.Root.TF.Reply (input d) (post d) (NR15.Flag.Ordered.TF.start d) (order d)
      (heavyArms d u) j (charcoal d) (wages d) n w b v (NR15.Root.TF.scale B) := by
  obtain ⟨x,r,y,k₀,step⟩ := a
  obtain ⟨v',w,b,run,res⟩ := ok
    (r.valid t.data t.active t.calendar t.safe m good binary sz) le
  have h : v' = v := J.pay.deterministic ⟨_,run,le_rfl⟩ ⟨k₀,step,le_rfl⟩
  rw [h,y] at res
  exact ⟨w,b,res⟩

end NR15.Flag.Aux
