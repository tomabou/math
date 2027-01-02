import NR15.Flag.DeckSetup

/-! Physical cost per slot, including the ledger unpacks. -/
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
    {e : Cells d → ℕ} {K₀ : ↥(TF.Children z k) → ℕ} {tag : L → ℕ}
    {f₀ : ↥(TF.Children z k) → ℕ} {x : Deck.Dock F} (r : Docked d b f₀ e K₀ tag x)
    {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (sz : 2 ≤ Fintype.card (Cells d) - 1)
    {n : ℕ} (le : Fintype.card (Cells d) ≤ n)
local notation "G₀" => heavyArms d b
local notation "t₀" => NR15.Root.TF.fee (G₀) (charcoal d) n


private theorem fourfold {a b m : ℕ} (u : b ≤ a) (t : a+1 ≤ m) : a+b ≤ m*4 := by omega

private theorem paid_size {I C : Type} [Fintype I] [Fintype C]
    (g : C → I) (u : Function.Injective g) (G : Finset I) (χ : I → Bool) (n : ℕ) :
    Fintype.card I + Fintype.card C ≤ NR15.Root.TF.fee G χ n := by
  have q := Fintype.card_le_of_injective g u
  have l : Fintype.card I+1 ≤ NR15.Root.TF.mass G χ :=
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans (Nat.le_add_right _ _)
  exact (fourfold q l).trans (Nat.mul_le_mul_left _ (Relay.scale_le n))

include r in
theorem Docked.size (n : ℕ) :
    Deck.length (Deck.source x) ≤ NR15.Root.TF.fee (G₀) (charcoal d) n :=
  r.source.work.trans_le (paid_size (hubCell d) (fun i j a => congrArg Sigma.fst a)
    (G₀) (charcoal d) n)

include a₀ e₀ cal safe m good rk binary member diff r ok sz le in
theorem Docked.solve [Nonempty (Wing d b)] :
    ∃ y C, Deck.Solve J x y (t₀) ∧
      Receipt d q e (G₀) (Deck.chosen x).2 y (Deck.limit x) (NR15.Root.TF.scale n) K₀ tag C ∧
      TagTree.Agrees (Deck.old x) y.2.2 (Deck.limit x) ∧ C.n + 1 = Fintype.card (Cells d) := by
  obtain ⟨y,C,p,t,v⟩ := Ready.finish a₀ e₀ cal safe m good rk binary member diff r.prepare ok sz le
  exact ⟨y,C,⟨(r.prepare.sized n).lo,Nat.cast_le.mpr (r.size n),p⟩,t,v⟩

end TF
end NR15.Flag.Ordered

