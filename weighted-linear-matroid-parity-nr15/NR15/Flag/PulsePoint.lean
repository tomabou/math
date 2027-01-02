import NR15.Flag.BayCharge
import NR15.Flag.CoastAll
import NR15.Flag.RibbonBill
import NR15.Flag.RayCharge
/-! A retirement signal at a ledger with public numerical names. -/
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
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open NR15.Flag.Pf.Tag.Setting
namespace Retire
open TF


open NR15.Flag.Aux.Pulse
variable {B : Finset L} {d : Ledger F N L} {U₀ : Bundle.Packet}

def beacon (x : Cabinet F) (t : ℤ) (d : Ledger F N L) (U : Bundle.Packet)
    (w : Record Y g i B) : Beacon where
  pivot := wageOn N x g i + t
  price := Price.weight (wageOn N x g) w + t
  arm := fun a => if e : ∃ l : Fin d.n, Bundle.name U l.val = a then point x t d e.choose w
    else ⟨False,0,0,0⟩

theorem beacon_at (a : Bundle.Stores d U₀) (j : Fin d.n)
    (w : Record Y g i B) (t : ℤ) :
    (beacon x t d U₀ w).arm (Bundle.name U₀ j.val) = point x t d j w := by
  have b : ∃ l : Fin d.n, Bundle.name U₀ l.val = Bundle.name U₀ j.val := ⟨_,rfl⟩
  have m : b.choose = j := Fin.ext (a.unique
    (mem_range.mpr (b.choose.isLt.trans_eq a.len.symm))
    (mem_range.mpr (j.isLt.trans_eq a.len.symm)) b.choose_spec)
  simp only [beacon,dite_eq_left b,m]

theorem beacon_arm (a : Bundle.Stores d U₀) (j : Fin d.n)
    (w : Record Y g i B) (t : ℤ) {b : ℕ} (e : Bundle.name U₀ j.val = b) :
    (beacon x t d U₀ w).arm b = point x t d j w := by
  rw [← e,beacon_at a]

end Retire
end NR15.Flag.Ordered

