import NR53.TrialCost

/-! Raise only the temporary tip axes. Original prices, weights
and column addresses are read as separate scalars. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}

open Front
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}
variable {M : ℕ} {d : Mem ℕ}
variable {f : Mem ℕ} {live : Mem Bool} {L' : Prices r e₀}

def adds (n r : ℕ) (live : Mem Bool) (d f : Mem ℕ) :=
  tab 0 n (fun j => totalN r (fun i =>
    if live i && decide (d i = j) then f i else 0))

def raised (x : PricedData F) (r : ℕ) (live : Mem Bool) (d f : Mem ℕ) : PricedData F :=
  let u := adds x.1.1.1 r live d f
  (x.1,tab 0 x.1.1.1 (fun j => x.2 j + 2*(u j:ℤ)))

namespace SignedChart
variable (h : SignedChart A e w L R place g x)
  (m : ∀ i : Fin r, live i.val = true ↔ i ∈ S)
  (y : ∀ i : ↥S, d i.val.val = (R.tip (.inr i)).val)
include h m y

theorem unchanged (j : Fin n) (v : ∀ i : ↥S, R.tip (.inr i) ≠ j) :
    adds x.1.1.1 r live d f j.val = 0 := by
  rw [adds,h.layout.length,tab_in _ _ j.isLt,totalN]
  apply sum_eq_zero
  intro i _
  split
  next q =>
    simp only [Bool.and_eq_true] at q
    obtain ⟨p,z⟩ := q
    let a := (⟨i,(m i).mp p⟩ : ↥S)
    exact (v a (Fin.ext ((y a).symm.trans (of_decide_eq_true z)))).elim
  · rfl

theorem extra (i : ↥S) : adds x.1.1.1 r live d f (R.tip (.inr i)).val = f i.val.val := by
  rw [adds,h.layout.length,tab_in _ _ (R.tip (.inr i)).isLt,totalN,sum_eq_single i.val]
  · simp [y i,(m _).mpr i.property]
  · intro j _ u
    split
    next q =>
      simp only [Bool.and_eq_true] at q
      obtain ⟨p,z⟩ := q
      let a := (⟨j,(m j).mp p⟩ : ↥S)
      have e' : R.tip (.inr a) = R.tip (.inr i) :=
        Fin.ext ((y a).symm.trans (of_decide_eq_true z))
      rw [h.toPhysical.tip_slot,h.toPhysical.tip_slot] at e'
      exact (u (congrArg Subtype.val (Sum.inr.inj (congrArg Prod.fst (h.inj e'))))).elim
    · rfl
  · simp

theorem adjust (v : ∀ i : ↥S, L.price i.val - (f i.val.val:ℤ) = L'.price i.val) :
    SignedChart A e w L' R place g (raised x r live d f) := by
  have b (j : Fin n) : (raised x r live d f).2 j.val =
      x.2 j.val + 2*(adds x.1.1.1 r live d f j.val:ℤ) :=
    by
      have e : j.val < x.1.1.1 := by rw [h.layout.length]; exact j.isLt
      simp only [raised,tab_in _ _ e]
  refine ⟨h.toPhysical,h.layout,?_,?_,?_⟩
  · intro i j a
    rw [b,b]
    have := h.nonneg _ _ a
    omega
  · intro j a
    rw [b,h.zero j a,h.unchanged m y j]; simp
    rintro i rfl
    exact a (h.toPhysical.temporary i).off
  · funext i
    have u := congrFun h.price i
    change x.2 (R.tip i) + x.2 (R.hub (R.tag i)) = _ at u
    change (raised x _ _ _ _).2 (R.tip i) + (raised x _ _ _ _).2 (R.hub (R.tag i)) = _
    rw [b,b,h.unchanged m y (R.hub (R.tag i))]
    · rcases i with i|i
      · rw [h.unchanged m y (R.tip (.inl i))]
        · simpa [charge] using u
        · intro j v
          rw [h.toPhysical.tip_slot,h.toPhysical.tip_slot] at v
          cases h.inj v
      · rw [h.extra m y]
        simp only [charge,Sum.elim_inr] at u ⊢
        have := v i; omega
    · intro j e'
      rw [h.toPhysical.tip_slot,h.toPhysical.hub_slot] at e'
      cases h.inj e'

end SignedChart
end NR53.Ordinary
