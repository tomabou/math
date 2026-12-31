import Rank2.Forest.ExposurePart

/-! Static labels carry a spanning certificate selected from
previously read Boolean answers. At most one new directed arc
is retained per new vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


variable {A B V : Set (Fin m)} {S : Finset (PairAt m)}
    {E : Fin m → Fin m → Prop}

def Reaches (V A : Set (Fin m)) (E : Fin m → Fin m → Prop) :=
  ∀ T ⊆ V, A ⊆ T → T ≠ V → ∃ i ∈ T, ∃ j ∈ V \ T, E i j

def Graph (S : Finset (PairAt m)) (i j : Fin m) := (i,j) ∈ S

theorem Reaches.insert (h : Reaches X A (Graph S)) (haX : A ⊆ X) (hu : u ∈ X) :
    Reaches (insert t X) A (Graph (insert (u,t) S)) := by
  intro T ht ha he
  by_cases hx : X ⊆ T
  · have hn : t ∉ T := fun hh => he (Set.Subset.antisymm ht (Set.insert_subset hh hx))
    exact ⟨u,hx hu,t,⟨Set.mem_insert _ _,hn⟩,Finset.mem_insert_self ..⟩
  have ha' : A ⊆ T ∩ X := fun _ hi => ⟨ha hi,haX hi⟩
  have hne : T ∩ X ≠ X := fun e => hx (fun i hi => (show i ∈ T ∩ X by rwa [e]).1)
  obtain ⟨i,hi,j,hj,hij⟩ := h _ Set.inter_subset_right ha' hne
  exact ⟨i,hi.1,j,⟨Set.mem_insert_of_mem _ hj.1,fun e => hj.2 ⟨e,hj.1⟩⟩,
    Finset.mem_insert_of_mem hij⟩

theorem sparse_aux (h : Reaches V A E) (hv : X ⊆ V) (ha : A ⊆ X)
    (hs : Reaches X A (Graph S)) (hk : S.card ≤ X.ncard)
    (he : ∀ i j, (i,j) ∈ S → i ∈ V ∧ j ∈ V ∧ E i j)
    (n : ℕ) (hb : m ≤ X.ncard+n) :
    ∃ D : Finset (PairAt m), D.card ≤ m ∧ Reaches V A (Graph D) ∧
      ∀ i j, (i,j) ∈ D → i ∈ V ∧ j ∈ V ∧ E i j := by
  induction n generalizing X S with
  | zero =>
    have eq : X = V := Set.eq_of_subset_of_ncard_le hv ((show V.ncard ≤ m by simpa using Set.ncard_le_card V).trans (by simpa using hb))
    subst X
    exact ⟨S,hk.trans (by simpa using Set.ncard_le_card V),hs,he⟩
  | succ n ih =>
    by_cases e : X = V
    · subst X
      exact ⟨S,hk.trans (by simpa using Set.ncard_le_card V),hs,he⟩
    obtain ⟨u,hu,t,ht,het⟩ := h X hv ha e
    have hc := Set.ncard_insert_of_notMem ht.2
    refine ih (X := insert t X) (S := insert (u,t) S) (Set.insert_subset ht.1 hv)
      (ha.trans (Set.subset_insert ..)) (hs.insert ha hu) ?_ ?_ ?_
    · rw [hc]
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ hk)
    · intro i j hij
      rcases Finset.mem_insert.mp hij with h'|h'
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
        exact ⟨hv hu,ht.1,het⟩
      exact he _ _ h'
    · rw [hc]; omega

theorem sparse (h : Reaches V A E) (ha : A ⊆ V) :
    ∃ D : Finset (PairAt m), D.card ≤ m ∧ Reaches V A (Graph D) ∧
      ∀ i j, (i,j) ∈ D → i ∈ V ∧ j ∈ V ∧ E i j :=
  sparse_aux (X := A) (S := ∅) h ha (Set.Subset.refl _) (fun _ ht h' hn =>
    (hn (Set.Subset.antisymm ht h')).elim) (by simp) (by simp) m (by omega)

end Rank2.Expose.Play

