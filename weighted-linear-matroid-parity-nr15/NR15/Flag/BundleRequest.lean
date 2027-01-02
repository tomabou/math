import NR15.Flag.BundleHeavy

/-! Produce the solver preconditions directly from the peeling data.
Labels and true columns occur only in the specifications. -/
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


open DNS.Spine
structure Represents (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))
    (e : Cells d → ℕ) (x : NR15.Root.TF.Request F) : Prop where
  stored : DNS.Spine.Stored (input d) (post d) e (charcoal d) x.1.1.1
  probe : ∀ i, x.1.1.2 (e i) = start d i
  rank : ∀ i, x.1.2.1 (e i) = order d i
  amount : ∀ i, x.1.2.2 (e i) = wages d i
  less : ∀ i, e i < x.2.1
  chosen : x.2.2 = (true,e (hubCell d b))

variable {x₀ : NR15.Root.TF.Request F}

include a₀ e₀ cal safe m good binary in
theorem Represents.valid (t : Represents d b e x₀) (sz : 2 ≤ Fintype.card (Cells d) - 1) :
    NR15.Root.TF.Valid (input d) (post d) (start d) (order d) (heavyArms d b) e
      (charcoal d) (wages d) x₀ := by
  have v := work good a₀.odd cal.labels.1.forgetful a₀.saved
    ((Calendar.panel a₀ e₀ z cal).sound safe) m (cal.sound (Calendar.lower a₀ cal safe))
  refine ⟨t.stored,v.stars,t.probe,t.rank,t.amount,t.less,?_,?_,?_,?_,
    ⟨_,v.value.entry⟩,fun i => Nat.zero_le _,v.saturated,v.endpt⟩
  · rw [t.chosen]
    exact ⟨_,rfl,hub_unexposed d b,heavy_star d b,thick d b v sz⟩
  · intro i j c
    rw [opposite good binary v i j c,Bool.not_not]
  · intro i j c
    have h := v.value.link i j c
    omega
  refine ⟨decide (s (R.hub k) = 1),?_⟩
  intro i c
  rw [charcoal,v.color.entry _ c]

end TF
end NR15.Flag.Ordered

