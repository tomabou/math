import NR15.Flag.OrderedRatedAdjust
import NR15.Flag.OrderedRevised

/-! At an active node all hypotheses for the enhanced ranking
come from the child ledgers and the highest-star property. -/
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



def Ledger.Ranked (d : Ledger F N L) (P : Tagged F (Fin N) L) (j : Fin N) :=
  Ordered.Ranked F (applyAt P) (code j none d.slides) d.issues (place d.n)

namespace TF
variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L}

def Report.Top (r : Report d) :=
  NR15.Root.Flag.LexNormal (input d) (post d) univ (start d) (order d) r.seq

end TF

open TF
namespace Calendar
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (valid : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))
variable [Fintype L] [DecidableEq F]

include a e c safe m seen valid

theorem certified {r : Report d} (top : r.Top) (v : Revision r) :
    ∃ src : Fin r.seq.length → ∀ i, (d i).Slot,
      (∀ i, pins (post d) (address d) (select (unit d) (src i)) = (r.seq.get i).2) ∧
      let y := adjustedLedger z k (coords d) r.seq v.cols r.tint r.price (sum (named d) ∘ src)
      y.Valid (Recover.restore z.split q z.boss P k) (R.hub k) p s ∧
      y.Ranked (Recover.restore z.split q z.boss P k) (R.hub k) := by
  obtain ⟨src,g,w⟩ := revised a e c safe m seen v
  refine ⟨src,g,w,?_⟩
  obtain ⟨ι,rk⟩ := top
  let π := fun i => ι (⟨i,none⟩ : Cells d)
  have p₁ : Function.Injective π := by
    intro i j b
    exact congrArg Sigma.fst ((rk.order _ _).mp b)
  have p₂ (i : All (unit d)) : ι (address d i) = π i.1 := (rk.order _ _).mpr rfl
  exact adjusted_ranked a.saved a.odd c.labels.1.forgetful (Calendar.panel a e z c |>.sound safe)
    m (c.sound (lower a c safe)) c.labels.1.account (boxes seen)
    (atlas seen a.odd c.labels.1.forgetful) costed (colored seen) v.adapt r.normal r.length
    valid p₁ p₂ (fun _ => rfl) rk g

end Calendar
end NR15.Flag.Ordered
