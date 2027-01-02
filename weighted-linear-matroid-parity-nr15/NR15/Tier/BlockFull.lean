import NR15.Tier.BlockOrder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Full dimension at the positive branch identifies the profile of
untruncated physical columns, so they can be read by one odd call. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Submodule Set Module
variable {F I Y K W : Type} [Field F] [LinearOrder K] [LinearOrder W]
  [Finite Y] [Fintype I] {v : Y → I → F} {key : Y → K} {w : Y → W}
  {a : I → ℤ} {c : Y → ℤ}

omit [Fintype I] in
theorem greedy_span (F : Type) [Field F] (v : Y → I → F)
    (_inj : Function.Injective key) :
    span F (range (v ∘ ((↑) : greedy F v key → Y))) = span F (range v) := by
  let z := fun _ : Y => (0:ℕ)
  have p := greedy_complete F v (w := z) (key := key) (fun _ _ _ => le_rfl) 0
  simp only [above,z,Function.comp_def,Nat.le_refl,ofPred_true,image_univ] at p
  exact p

theorem greedy_full
    (inj : Function.Injective key) (lo : Lower a c v)
    (full : span F (range (equalPart a c v)) = ⊤)
    (ord : ∀ x y, v x ≠ 0 → v y ≠ 0 → key x < key y → c x ≤ c y) :
    greedy F (equalPart a c v) key = greedy F v key := by
  classical
  have s := live_subset lo ord
  let E := greedy F (equalPart a c v) key
  let G := greedy F v key
  let := Fintype.ofFinite E
  let := Fintype.ofFinite G
  have m : finrank F (I → F) ≤ Fintype.card E := by
    have q := finrank_span_le_card (R := F)
      (range (equalPart a c v ∘ ((↑) : E → Y)))
    rw [greedy_span F _ inj,full,finrank_top] at q
    exact q.trans (by rw [Set.toFinset_card]; exact Fintype.card_range_le (equalPart a c v ∘ ((↑) : E → Y)))
  have n := (greedy_indep F v inj).fintype_card_le_finrank
  let r : E → G := fun i => ⟨i.val,s i.property⟩
  have b := Fintype.bijective_iff_injective_and_card r
  have d : Function.Injective r := fun i j e => Subtype.ext (congrArg (fun i : G => i.val) e)
  have h := b.mpr ⟨d,(Fintype.card_le_of_injective r d).antisymm (n.trans m)⟩
  apply Set.Subset.antisymm s
  intro i hi
  obtain ⟨j,e⟩ := h.2 ⟨i,hi⟩
  exact (show j.val = i from congrArg (fun i : G => i.val) e) ▸ j.property

theorem full_tiers
    (inj : Function.Injective key) (lo : Lower a c v)
    (full : span F (range (equalPart a c v)) = ⊤)
    (ord : ∀ x y, v x ≠ 0 → v y ≠ 0 → key x < key y → c x ≤ c y)
    (h : BlockOrder F (equalPart a c v) key w) :
    Tiers F (equalPart a c v) w ((↑) : greedy F v key → Y) := by
  rw [← greedy_full inj lo full ord]
  exact h.tiers inj

end NR15.Tier
