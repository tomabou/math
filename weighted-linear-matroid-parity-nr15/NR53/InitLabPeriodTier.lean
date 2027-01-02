import NR53.BandsTree

/-! Pivot inheritance is needed only when a child itself contributes a printed record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Phys Phys.Bands Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool} {μ : Fin n → ℕ}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}

inductive Tier (μ : Fin n → ℕ) (γ : Fin n → Bool) : (Fin n → Pile F) → Set (Fin n) → Fin n → Prop
  | flat {h : Fin n → Pile F} {L : Set (Fin n)} {j : Fin n} (inSet : j ∈ L) (size : binary γ L)
      (empty : ∀ i ∈ L, (h i).2.1 = 0) : Tier μ γ h L j
  | more {h : Fin n → Pile F} {L : Set (Fin n)} {j : Fin n} (inSet : j ∈ L) (size : binary γ L)
      (room : ∀ i ∈ L, 0 < (h i).2.1)
      (address : ∀ i ∈ L, (Pile.top (h i)).2.1 < n)
      (below : ∀ k, (childAt h L k).Nonempty → Tier μ γ (lower h) (childAt h L k) k)
      (rule : ∀ k, k ∈ childAt h L k → μ k < (lower h k).2.1 → IndexStack.wide k (childAt h L k) →
        agree γ L (childAt h L k) → linked γ k j) : Tier μ γ h L j

theorem Tier.thin (t : Tier μ γ h L j) : ThinPile γ h L := by
  induction t with
  | flat _ b e => exact .leaf b e
  | more _ b r _ _ _ ih => exact .node b r ih

theorem Tier.here (t : Tier μ γ h L j) : j ∈ L := by cases t <;> assumption

theorem Tier.down (t : Tier μ γ h L j) (w : (childAt h L k).Nonempty)
    (a : ∀ i ∈ L, 0 < (h i).2.1) : Tier μ γ (lower h) (childAt h L k) k := by
  cases t with
  | more _ _ _ _ y => exact y _ w
  | flat z _ e => exact ((a _ z).ne (e _ z).symm).elim

theorem Tier.change (t : Tier μ γ h L j)
    (w : ∀ i ∈ L, (h i).2 = (h' i).2 ∨ Pile.Same (h i) (h' i)) :
    Tier μ γ h' L j := by
  induction t generalizing h' with
  | flat m s v =>
    exact .flat m s (fun i t => by
      have b := w i t
      exact ((b.elim (congrArg Prod.fst) Pile.Same.height)).symm.trans (v i t))
  | @more h L j m s v a _ r ih =>
    have d (i) (e : i ∈ L) : (h i).2.1 = (h' i).2.1 :=
      (w i e).elim (congrArg Prod.fst) Pile.Same.height
    have top (i) (e : i ∈ L) : Pile.top (h i) = Pile.top (h' i) := by
        rcases w i e with f|f
        · simp [Pile.top,f]
        · exact f.last (v _ e)
    have l (k) : childAt h' L k = childAt h L k := by
      ext i
      refine and_congr_right fun e => ?_
      rw [top i e]
    refine .more m s (fun i t => (v i t).trans_eq (d i t))
      (fun i t => by rw [← top i t];exact a i t) ?_ (fun k => by
        rw [l]
        intro e v'
        refine r k e ?_
        change μ k < (h k).2.1 - 1
        rw [d k e.1]
        exact v')
    intro k y
    rw [l] at y ⊢
    refine ih k y ?_
    intro i t
    rcases w i t.1 with f|f
    · exact .inl (by simp [lower,Pile.pop,f])
    · exact .inr (f.prev (v i t.1))

def RegionTrees (μ : Fin n → ℕ) (R : Hubs D H) (h : Fin n → Pile F) (γ : Fin n → Bool) :=
  ∀ k, Tier μ γ h {i | R.ofAxis i = k} (R.hub k)

theorem RegionTrees.exactSize (b : RegionTrees μ R h γ) : ExactSize R h γ := fun k => (b k).thin

theorem ordered_tier (u : Bands.Tree γ h L j) (μ : Fin n → ℕ) :
    Tier μ γ h L j := by
  induction u with
  | flat h b e => exact .flat h b e
  | more v b w l _ s ih => exact .more v b w l ih (fun k _ _ => s k)

end NR53.Branched.Rescan.Period
