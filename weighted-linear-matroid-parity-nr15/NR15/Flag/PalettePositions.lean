import NR15.Flag.PaletteIndexPay
import NR15.Flag.PaletteCell
import NR15.Flag.SlotBounds

/-! Positions of a ledger on a given physical roster. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {u : Bundle.Packet} {w : Finset (Fin N)} {θ : d.Slot → Fin N}
  {σ : Mem ℕ} {J : Ids} 
  (v : AtCell x y s g i d)
  (e₀ : ∀ j, j ∈ w ↔ j ∈ Level.cell x g i)
  (size : d.n+1 = #w)
  (st : Bundle.Stores d u)
  (dye : ∀ j : Fin N, s j = TF.tone (decide (j.val < Level.count x)))
  (h₀ : Fold.Names J w)

structure Positioned (x : Cabinet F) (g : ℕ) (i : Fin N) (d : Ledger F N (Fin m))
    (σ : Mem ℕ) (θ : d.Slot → Fin N) : Prop where
  pivot : θ none = i
  inside : ∀ j, θ j ∈ Level.cell x g i
  inj : Function.Injective θ
  exact_pos : ∀ j : Fin d.n, σ j.val = (θ (some j)).val
  color : ∀ j, d.tint j = TF.tone (decide ((θ (some j)).val < Level.count x))

theorem exact_space (u₀ : ∀ a, θ a ∈ w) (h : Function.Injective θ)
    (size : d.n+1 = #w) {j : Fin N} (l : j ∈ w) :
    ∃ a, θ a = j := by
  have e : univ.image θ = w := by
    apply Finset.eq_of_subset_of_card_le
    · intro j m; obtain ⟨j,_,rfl⟩ := mem_image.mp m; exact u₀ _
    rw [card_image_of_injective _ h,card_univ,← size]; simp [Ledger.Slot]
  rw [← e,mem_image] at l
  exact ⟨l.choose,l.choose_spec.2⟩

include e₀ size in
theorem Positioned.covers (u₀ : Positioned x g i d σ θ)
    (m : j ∈ Level.cell x g i) : ∃ a, θ a = j :=
  exact_space (fun a => (e₀ _).mpr (u₀.inside a)) u₀.inj size ((e₀ _).mpr m)

theorem Positioned.away (u₀ : Positioned x g i d σ θ) (a) :
    θ (some a) ≠ i := fun e => Option.some_ne_none _ (u₀.inj (e.trans u₀.pivot.symm))

theorem tone_inj : Function.Injective TF.tone := by
  intro v w h
  cases v <;> cases w <;> norm_num [TF.tone] at *

end NR15.Flag.Ordered
