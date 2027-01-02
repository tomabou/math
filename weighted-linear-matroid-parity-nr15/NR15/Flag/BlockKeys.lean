import NR15.Flag.BlockPanelPay

/-! A single marker covers any choice of the continuing child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open DNS.Spine
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type*} {T : ι → ℝ}

namespace Panel
variable {x : Panel F} {e : I → ℕ} {S : Finset I} {h : I → I} {χ : I → Bool}

structure Keys (e : I → ℕ) (S : Finset I) (h : I → I) (χ : I → Bool) (x : Panel F) : Prop where
  inj : Function.Injective e
  listed : Stack.Lists (all x) (names e)
  color : ∀ i, ink x (e i) = χ i
  owner : ∀ i, home x (e i) = e (h i)
  lateral : ∀ i, side x (e i) = true ↔ i ∈ S

namespace Keys
variable (g : Keys e S h χ x)
include g

theorem black_list : Stack.Lists (black x) ((dark χ univ).image e) :=
  selection g.listed fun i => by simp [dark,g.color]

theorem side_list : Stack.Lists (aside x) (S.image e) :=
  selection g.listed g.lateral

theorem extra_list : Stack.Lists (extra x) ((dark χ S).image e) :=
  selection g.listed fun i => by simp [dark,g.color,g.lateral,and_comm]

theorem size :
    charge x = (Fintype.card I + 1:ℝ) * ((dark χ S).card + 1) +
      ((dark χ univ).card + 1:ℝ) * (S.card + 1) := by
  simp only [charge,g.listed.2,g.extra_list.2,g.black_list.2,g.side_list.2,names,
    card_image_of_injective _ g.inj,card_univ]

theorem member (i : I) : e i ∈ support (all x) := g.listed.1.symm ▸ named e i

theorem black_mem (i : I) (t : χ i = true) : e i ∈ support (black x) := by
  rw [g.black_list.1]
  exact mem_image_of_mem _ (by simp [dark,t])

theorem side_mem (i : I) (t : i ∈ S) : e i ∈ support (aside x) :=
  g.side_list.1.symm ▸ mem_image_of_mem e t

theorem extra_mem (i : I) (t : χ i = true) (m : i ∈ S) : e i ∈ support (extra x) := by
  rw [g.extra_list.1]
  exact mem_image_of_mem _ (mem_filter.mpr ⟨m,t⟩)

theorem crossing (i j : I) (d : h i ≠ h j) (t : χ i ≠ χ j) :
    hit x (e i) (e j) := by
  have apart : i ∈ S ∨ j ∈ S := by
    by_contra! q
    have z₁ := mt (g.lateral i).mp q.1
    have z₂ := mt (g.lateral j).mp q.2
    simp only [side,g.owner,decide_eq_true_eq,ne_eq,not_not] at z₁ z₂
    exact d (g.inj (Nat.succ.inj (z₁.trans z₂.symm)))
  have inked : χ i = true ∨ χ j = true := by
    cases a : χ i <;> cases b : χ j <;> simp_all
  rcases apart with a|a <;> rcases inked with b|b
  · exact Or.inr (Or.inr (Or.inl ⟨g.extra_mem i b a,g.member j⟩))
  · exact Or.inl ⟨g.side_mem i a,g.black_mem j b⟩
  · exact Or.inr (Or.inl ⟨g.black_mem i b,g.side_mem j a⟩)
  exact Or.inr (Or.inr (Or.inr ⟨g.member i,g.extra_mem j b a⟩))

theorem load (i j : I) :
    slice₄ x (e i) (e j) = if χ i = χ j then 0 else if h i = h j then 0 else
      if wage x (e i) + wage x (e j) = 0 then base x (e i) (e j) else 0 := by
  simp only [get,use,g.color,g.owner,g.inj.eq_iff]
  by_cases c : χ i = χ j
  · simp [c]
  by_cases q : h i = h j
  · simp [q,c]
  exact ite_eq_left (g.crossing i j q c)

end Keys
end Panel
end NR15.Flag.Numerical
