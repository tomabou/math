import NR15.Flag.BundleCertify

/-! Any admissible physical solver reply compiles to a ledger, sorted
replay plans, and a support dictionary. The labels and basis witnessing
correctness are constructed from the common peeling calendar. -/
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


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

open Bundle NR15.Root.Flag

variable [Fintype U] {d b}
    (a₀ : Data A τ f pay R p s h P T)
    (e₀ : ∃ i, (h i).2.1 ≠ 0)
    (cal : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (rk : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    {j : Fin N} (member : j ∈ stems z b.val) (diff : j ≠ R.hub k)
    {e : Cells d → ℕ} {a n Z : ℕ} {H₀ : Finset (Cells d)}
    {v : Cells d → Cells d → F} {σ : Roster.Sheet F}
    (set : ∀ i, pole d b i ∈ H₀)
    (all : ∀ i ∈ H₀, ∃ j, pole d b j = i)
    (bi : Function.Injective e) (lim : ∀ i, e i < n)
    {x : Packet} (pr : Stores (d b) x) (src : x.1 = σ.1)
    (names : ∀ i, σ.1.2 (wireKey d b i) = e (pole d b i))
    {w : Sequence (Cells d) F}
    (billed : NR15.Root.TF.Reply (input d) (post d) (start d) (order d)
      H₀ e (charcoal d) (wages d) a w v σ.2 Z)
    {A₀ : TagTree.Array} {μ : Mem ℕ}
    {K₀ : ↥(TF.Children z k) → ℕ} {tag : L → ℕ}
    (ready : ∀ i : Cells d, post d i ≠ i →
      TagTree.Valid A₀ n (μ (e i)) ((tagsOf i).image tag) (2 + K₀ i.1))
local notation "job₀" => Bundle.delivery σ n (Prod.fst (h (R.hub k)))
local notation "out₀" => Bundle.emit (job₀,μ,A₀)


include a₀ e₀ cal safe m good rk binary member diff set all bi lim pr src names billed ready in
theorem complete [Nonempty (Wing d b)] :
    ∃ y, Receipt d q e H₀ x (out₀) n Z K₀ tag y := by
  let r₀ := report good binary billed.valid.correct billed.valid.normal billed.valid.length
  have len : σ.1.1 = (d b).n := by rw [← src]; exact pr.len
  have l := attach (r:=r₀) a₀.saved a₀.odd cal.labels.1.forgetful
    ((Calendar.panel a₀ e₀ z cal).sound safe) m (cal.sound (Calendar.lower a₀ cal safe))
    cal.labels.1.account good member diff billed.valid set len names
  let b₀ := revised (r:=r₀) billed.valid set l (painted good binary) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨c,u,v,t⟩ := Calendar.certified (r:=r₀) a₀ e₀ cal safe m good rk billed.accepted.flag b₀
  exact ⟨_,certify (r:=r₀) a₀.odd cal.labels.1.forgetful good billed.valid set l
    (painted good binary) (fun _ => rfl) (fun _ => rfl) bi lim all pr src billed ready u rfl v t⟩

end TF
end NR15.Flag.Ordered

