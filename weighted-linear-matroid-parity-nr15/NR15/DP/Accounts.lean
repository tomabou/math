import NR15.DP.Black

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {r s u : ℕ → ℕ} {B Y : Columns F} {χ ψ γ : ℕ → Bool}
    {H K U X J T : Finset ℕ}

theorem Coarsens.inj (m : Coarsens V r s) (q : Heads V s) :
    Set.InjOn r (leaders V s) := by
  intro i hi j hj e
  obtain ⟨a,b⟩ := q.leaders_iff.mp hi
  obtain ⟨c,d⟩ := q.leaders_iff.mp hj
  exact b.symm.trans ((m _ a _ c e).trans d)

theorem Classes.dark_growth (p : Classes R V A r) (g : Open R V A)
    (e : Bipartite R V A γ χ) (pr : P ⊆ R) (sr : S ⊆ R)
    (q : Heads (V ∩ S) s) (m : Coarsens (V ∩ S) r s) (o : Open S (V ∩ S) B)
    (w : ∀ i ∈ V ∩ S, i ∉ E → ψ i = χ i ∧ ∀ j ∈ S, B i j = act P j (Y j) (A i)) :
    (dark (leaders (V ∩ S) s) ψ).card ≤
      (dark (leaders V r) χ).card + ((P ∩ V).card + E.card) := by
  have h : (dark (leaders (V ∩ S) s) ψ).image r ⊆
      dark (leaders V r) χ ∪ (P ∩ V ∪ E).image r := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact p.survivor g e pr sr q m o w hi
  have a := (card_le_card h).trans (card_union_le ..)
  rw [card_image_of_injOn ((m.inj q).mono (show (↑(dark (leaders (V ∩ S) s) ψ) :
    Set ℕ) ⊆ ↑(leaders (V ∩ S) s) from fun _ h => (mem_dark.mp h).1))] at a
  exact a.trans (Nat.add_le_add_left (card_image_le.trans (card_union_le _ _)) _)

theorem Coarsens.growth (m : Coarsens (V ∩ S) r s) (q : Heads (V ∩ S) s) :
    (leaders (V ∩ S) s).card ≤ (leaders V r).card := by
  rw [← card_image_of_injOn (m.inj q)]
  exact card_le_card (image_subset_iff.mpr fun _ h =>
    mem_image_of_mem r (mem_inter.mp (q.leaders_iff.mp h).1).1)

theorem subset_spent (h : U ⊆ H) (k : K ⊆ H) (m : U ∩ K ⊆ X) :
    U.card + K.card ≤ H.card + X.card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset h k)) (card_le_card m)

/-- Successful comparisons consume every position reached by the search,
even if only one name was needed to visit several of its copies. -/
theorem Charges.spent (p : Charges R V A a b D) (k : Best R (Pair V A a b) P)
    (u : D ⊆ H) : D.card + (H ∩ living R V A a b P).card ≤ H.card := by
  have x : Disjoint D (H ∩ living R V A a b P) :=
    disjoint_left.mpr fun j hj hs => p.win P k j hj (mem_living.mp (mem_inter.mp hs).2)
  rw [← card_union_of_disjoint x]
  exact card_le_card (union_subset u inter_subset_left)

/-- Any opened leader still first at the end either belongs to the
components of T, or points to a *different* old leader of the same
color in its component. -/
def Debit (s : ℕ → ℕ) (U H T : Finset ℕ) :=
  U ⊆ H ∧ ∀ i ∈ U, s i = i → i ∈ T ∨ ∃ j ∈ H, j ≠ i ∧ s j = i

theorem Debit.fee (a : Debit s U H T) (k : K ⊆ H) (l : ∀ i ∈ K, s i = i) :
    U.card + 2*K.card ≤ 2*H.card + T.card := by
  have b : U ∩ K ⊆ T ∪ (H \ K).image s := by
    intro i hi
    obtain ⟨v,h⟩ := mem_inter.mp hi
    rcases a.2 _ v (l _ h) with t|⟨j,p,n,e⟩
    · exact mem_union_left _ t
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨p,
      fun w => n ((l j w).symm.trans e)⟩,e⟩)
  have d := subset_spent a.1 k b
  have f := card_union_le T ((H \ K).image s)
  have z : ((H \ K).image s).card ≤ (H \ K).card := card_image_le
  have x := card_sdiff_add_card_eq_card k
  omega

theorem Debit.leaders (a : Debit s U (DP.leaders V r) T)
    (m : Coarsens V r s) (p : Heads V r) (q : Heads V s) :
    U.card + 2*(DP.leaders V s).card ≤ 2*(DP.leaders V r).card + T.card :=
  a.fee (m.sub p q) (fun _ h => (q.leaders_iff.mp h).2)

theorem Debit.colors (a : Debit s U (dark (DP.leaders V r) χ) T)
    (m : Coarsens V r s) (p : Heads V r) (q : Heads V s) :
    U.card + 2*(dark (DP.leaders V s) χ).card ≤
      2*(dark (DP.leaders V r) χ).card + T.card :=
  a.fee (filter_subset_filter _ (m.sub p q))
    fun _ h => (q.leaders_iff.mp (mem_dark.mp h).1).2


end NR15.DP
