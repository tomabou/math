import NR15.Tier.MarketBasis

/-! Colours can be read from the black rows of each column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

open NR53.Phys.Bands.Level

theorem exists_color (k : Fin d.n) :
    ∃ b, MonoRow (NR15.Root.Tags.tint (warehouse d.x)) b (d.entire α β k) := by
  let z := warehouse d.x
  have unit (j : Fin d.n) : MonoRow (NR15.Root.Tags.tint z) (NR15.Root.Tags.tint z j) (axis F j) := by
    intro i v
    by_cases e : i = j
    · rw [e]
    exact (v (by simp [axis,e])).elim
  by_cases h : d.R.ofAxis k ∈ others d.R d.f
  · obtain ⟨⟨i,y⟩,rfl⟩ := (d.codes α β k).mpr h
    change ∃ b, MonoRow _ b (d.entire α β (d.slot α β i y))
    rw [d.is_slot]
    by_cases e : d.labels α β i y = ∅
    · rw [d.empty_vector α β i y e]
      exact ⟨_,unit _⟩
    obtain ⟨c,_,u⟩ := d.arm_vector α β i y e
    obtain ⟨b,t⟩ := d.deployed.pure.mono (label:=d.labels α β) i y
    rw [u]
    exact ⟨b,fun j e => t j (fun m => e (by rw [Pi.smul_apply,m,smul_zero]))⟩
  rw [d.is_unit α β k h]
  exact ⟨_,unit _⟩

theorem black_iff (i : Fin d.n) :
    NR15.Root.Tags.tint (warehouse d.x) i = true ↔ i.val < Digit.height d.x := by
  change decide ((if row (start (warehouse d.x) 0) d.n i then (1:ℤ) else -1) = 1) = true ↔ _
  rw [decide_eq_true_eq]
  by_cases h : row (start (warehouse d.x) 0) d.n i = true
  · rw [ite_eq_left h]
    exact iff_of_true rfl (row_iff.mp h)
  rw [ite_eq_right h]
  exact iff_of_false (by decide) (fun b => h (row_iff.mpr b))

def ink (k : Fin d.n) := decide (∃ i : Fin d.n,
  i.val < Digit.height d.x ∧ d.entire α β k i ≠ 0)

theorem mono (k : Fin d.n) :
    MonoRow (NR15.Root.Tags.tint (warehouse d.x)) (d.ink α β k) (d.entire α β k) := by
  obtain ⟨b,h⟩ := d.exists_color α β k
  intro i t
  apply Bool.eq_iff_iff.mpr
  rw [ink,decide_eq_true_eq]
  refine ⟨fun u => ⟨i,(d.black_iff i).mp u,t⟩,?_⟩
  rintro ⟨j,e,m⟩
  exact (h i t).trans ((h j m).symm.trans ((d.black_iff j).mpr e))

theorem white_zero (k : Fin d.n) (a : d.ink α β k = true) (i : Fin d.n)
    (b : ¬ i.val < Digit.height d.x) : d.entire α β k i = 0 :=
  not_ne_iff.mp fun y => b ((d.black_iff i).mp ((d.mono α β k i y).trans a))

variable {m : ℕ}

theorem ceiling (k : Fin m ↪ Fin d.n) (h : ∀ j, d.ink α β (k j) = true) :
    m ≤ Digit.height d.x := by
  let g : Fin m → Fin (Digit.height d.x) → F := fun j i =>
    if b : i.val < d.n then d.entire α β (k j) ⟨i.val,b⟩ else 0
  let l : (Fin (Digit.height d.x) → F) →ₗ[F] Fin d.n → F := {
    toFun := fun a i => if b : i.val < Digit.height d.x then a ⟨i.val,b⟩ else 0
    map_add' := by intro a b; funext i; simp only [Pi.add_apply]; split <;> simp
    map_smul' := by intro t a; funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp }
  have e : l ∘ g = d.entire α β ∘ k := by
    funext j i
    simp only [Function.comp_apply,l,g,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rw [dite_eq_left i.isLt]
    next b => exact (d.white_zero α β (k j) (h j) i b).symm
  have b : LinearIndependent F g := LinearIndependent.of_comp l
    (e.symm ▸ (d.independent α β).comp k k.injective)
  simpa only [Module.finrank_pi,Fintype.card_fin] using b.fintype_card_le_finrank

end Desk
end NR15.Tier.Market
