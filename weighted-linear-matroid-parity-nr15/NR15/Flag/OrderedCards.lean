import NR15.Flag.OrderedWord

/-! Transport of choices between at-most-one and total tuples. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

theorem faithful (seed : ∀ i,U i) : Function.Injective (select seed) := by
  intro a b e
  funext i
  by_cases p : a i = seed i
  · by_cases q : b i = seed i
    · exact p.trans q.symm
    let k : All seed := ⟨i,⟨b i,q⟩⟩
    have g := (mem_select seed b k).mpr rfl
    rw [← e] at g
    exact ((mem_select seed a k).mp g).symm
  let k : All seed := ⟨i,⟨a i,p⟩⟩
  have g := (mem_select seed a k).mpr rfl
  rw [e] at g
  exact (mem_select seed b k).mp g

theorem onto (seed : ∀ i,U i) : Function.Surjective (select seed) := by
  intro a
  let prop (i : ↥T) := ∃ y : Pick seed i, (⟨i,y⟩ : All seed) ∈ a.val
  let b (i : ↥T) := if h : prop i then h.choose.val else seed i
  refine ⟨b,Subtype.ext ?_⟩
  ext ⟨i,y⟩
  rw [mem_select]
  change y.val = b i ↔ _
  by_cases h : prop i
  · rw [show b i = h.choose.val from dite_eq_left h]
    constructor
    · intro q
      rw [Subtype.ext q]
      exact h.choose_spec
    intro p
    have e : (⟨i,y⟩ : All seed) = ⟨i,h.choose⟩ := a.prop p h.choose_spec rfl
    exact congrArg Subtype.val (Sigma.mk.inj e).2.eq
  rw [show b i = seed i from dite_eq_right h]
  exact ⟨fun n => (y.prop n).elim,fun m => (h ⟨y,m⟩).elim⟩

def cards (seed : ∀ i,U i) : (∀ i,U i) ≃ Choice (owner seed) :=
  Equiv.ofBijective _ ⟨faithful seed,onto seed⟩

end NR15.Flag.Ordered
