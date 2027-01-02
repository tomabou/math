import NR15.Flag.OrderedAdjusted

/-! Parent ledgers with adjusted leading columns. The unmodified
solver remains the source of every support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace TF
variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L}

structure Revision (r : Report d) where
  cols : Fin r.seq.length → Cells d → F
  adapt : Adapt r.seq cols
  hue : ∀ i, solid (tones d) (r.tint i) (cols i)
  fee : ∀ i, solid (wages d) (r.price i) (cols i)

def keep (r : Report d) : Revision r where
  cols := emitted r.seq
  adapt i := ⟨1,one_ne_zero,by simp⟩
  hue := r.hue
  fee := r.fee

end TF
namespace Calendar
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)

variable [Fintype L] [DecidableEq F]

include a e c safe m seen in
theorem revised {r : Report d} (v : Revision r) :
    ∃ src : Fin r.seq.length → ∀ i, (d i).Slot,
      (∀ i, pins (post d) (address d) (select (unit d) (src i)) = (r.seq.get i).2) ∧
      (adjustedLedger z k (coords d) r.seq v.cols r.tint r.price (sum (named d) ∘ src)).Valid
        (Recover.restore z.split q z.boss P k) (R.hub k) p s :=
  TF.adjusted a.saved a.odd c.labels.1.forgetful (Calendar.panel a e z c |>.sound safe)
    m (c.sound (lower a c safe)) c.labels.1.account (boxes seen)
    (atlas seen a.odd c.labels.1.forgetful) costed (colored seen) v.adapt r.normal r.length
    (colors seen) (rates seen) v.hue v.fee

end Calendar
end NR15.Flag.Ordered

