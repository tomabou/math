import NR15.Root.Observation

/-! Root commitments at a fixed numerical price. All support comparisons
in this file are on real pair IDs. Results at different cutoffs may use
completely different internal augmenting paths. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset
open scoped symmDiff

variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p}
  {D : Prices r e} {w c : Fin p → ℤ} {B J K X : Selection p}
  {I S T U : Selection r} {G g n : ℕ}

theorem NoNeutral.reprice (a : NoNeutral A w D B I) (E : Prices r e) :
    NoNeutral A w E B I := by
  intro K k
  refine a _ ⟨k.basis,k.sub,?_⟩
  have q := k.exactCost
  unfold slack potential at *
  omega

structure Cut (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (I : Selection r) (J : Selection p) (S : Selection r) : Prop where
  tie : Tight A w D B I J S
  fixed : FixedMax A w D B I J S

/-- A capped answer. The limit counts successfully consumed pairs of
singletons. One last unsuccessful trial suffices for early termination. -/
structure Capped (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (I : Selection r) (J : Selection p) (S : Selection r)
    (G g : ℕ) : Prop extends Cut A w D B I J S where
  count : (I \ S).card = 2*g
  bounded : g ≤ G
  stop : g < G → Closed A w D B I J S

theorem Capped.gain (h : Feasible A w D B I) (a : Capped A w D B I J S G g) :
    J.card = B.card + g ∧ S.card + 2*g = I.card ∧ 2*g ≤ r := by
  have := h.basis.2
  have := a.tie.basis.2
  have := a.count
  have := card_sdiff_add_card_eq_card a.tie.sub
  omega

theorem Capped.all (h : Feasible A w D B I) (a : Capped A w D B I J S G g)
    (big : r ≤ 2*G) : Closed A w D B I J S := by
  by_cases k : g < G
  · exact a.stop k
  have := (a.gain h).2.1
  have := h.basis.2
  intro _ _ _ sub _
  exact eq_of_subset_of_card_le sub (by omega)

theorem Capped.zero (no : NoNeutral A w D B I) (a : Capped A w D B I J S G 0) :
    J = B ∧ S = I := by
  have e : S = I :=
    eq_of_subset_of_card_le a.tie.sub (by
      have := a.count
      have := card_sdiff_add_card_eq_card a.tie.sub
      omega)
  subst S
  exact ⟨no _ a.tie,rfl⟩

theorem Capped.unchanged (h : Feasible A w D B I) (no : NoNeutral A w D B I)
    (G : ℕ) (endTest : G ≠ 0 → Exhausted A w D B I) : Capped A w D B I B I G 0 :=
  ⟨⟨Tight.refl h.basis,fun _ t _ => no _ t⟩,by simp,Nat.zero_le _,
    fun z _ _ t _ _ => endTest z.ne' _ _ t⟩

theorem Cut.feasible (h : Feasible A (markedCost c B) D B I)
    (a : Cut A (markedCost c B) D B I J S) :
    Feasible A (markedCost c J) D J S := by
  rw [← observe_marked c B J]
  exact observe_feasible (h.exchange a.tie) _

theorem Cut.noNeutral (h : Feasible A (markedCost c B) D B I)
    (a : Cut A (markedCost c B) D B I J S) :
    NoNeutral A (markedCost c J) D J S := by
  rw [← observe_marked c B J]
  exact (fixed_iff h a.tie).mp a.fixed

theorem Cut.exhausted (h : Feasible A (markedCost c B) D B I)
    (a : Cut A (markedCost c B) D B I J S) :
    Closed A (markedCost c B) D B I J S ↔ Exhausted A (markedCost c J) D J S := by
  rw [← observe_marked c B J]
  exact closed_iff h a.tie

theorem disjoint_delta (s : B ∆ J ⊆ B ∆ K) : Disjoint (B ∆ J) (J ∆ K) := by
  refine disjoint_left.mpr ?_
  intro i a b
  have c := s a
  simp only [Finset.mem_symmDiff] at a b c
  tauto

theorem delta_add (s : B ∆ J ⊆ B ∆ K) : B ∆ K = (B ∆ J) ∪ (J ∆ K) := by
  ext i
  have t : i ∈ B ∆ J → i ∈ B ∆ K := fun a => s a
  simp only [mem_union,Finset.mem_symmDiff] at t ⊢
  tauto

theorem delta_mono (s : B ∆ J ⊆ B ∆ K) (t : B ∆ K ⊆ B ∆ X) : J ∆ K ⊆ J ∆ X := by
  intro i a
  have d : i ∈ B ∆ J → i ∈ B ∆ K := fun a => s a
  have f : i ∈ B ∆ K → i ∈ B ∆ X := fun b => t b
  simp only [Finset.mem_symmDiff] at d f a ⊢
  tauto

theorem Cut.nonrepeat (h : Feasible A (markedCost c B) D B I)
    (a : Cut A (markedCost c B) D B I J S)
    (b : Tight A (markedCost c J) D J S K T) :
    Disjoint (B ∆ J) (J ∆ K) ∧ B ∆ K = (B ∆ J) ∪ (J ∆ K) ∧
      (B ∆ K).card = (B ∆ J).card + (J ∆ K).card := by
  have s := ((marked_after h a.tie).mp b).2.2
  exact ⟨disjoint_delta s,delta_add s,(congrArg Finset.card (delta_add s)).trans
    (card_union_of_disjoint (disjoint_delta s))⟩

theorem Cut.append (h : Feasible A (markedCost c B) D B I)
    (a : Cut A (markedCost c B) D B I J S)
    (b : Cut A (markedCost c J) D J S K T) :
    Cut A (markedCost c B) D B I K T := by
  obtain ⟨t,sub,q⟩ := (marked_after h a.tie).mp b.tie
  refine ⟨t,?_⟩
  intro X u d
  exact b.fixed X ((marked_after h a.tie).mpr ⟨u,sub,Subset.trans q d⟩) (delta_mono q d)

theorem Cut.append_closed (h : Feasible A (markedCost c B) D B I)
    (a : Cut A (markedCost c B) D B I J S)
    (b : Cut A (markedCost c J) D J S K T) :
    Closed A (markedCost c J) D J S K T ↔ Closed A (markedCost c B) D B I K T :=
  (b.exhausted (a.feasible h)).trans ((a.append h b).exhausted h).symm

theorem Capped.append {H : ℕ} (h : Feasible A (markedCost c B) D B I)
    (a : Capped A (markedCost c B) D B I J S G G)
    (b : Capped A (markedCost c J) D J S K T H n) :
    Capped A (markedCost c B) D B I K T (G+H) (G+n) := by
  refine ⟨a.toCut.append h b.toCut,?_,Nat.add_le_add_left b.bounded _,?_⟩
  · have := (a.gain h).2.1
    have := (b.gain (a.toCut.feasible h)).2.1
    have := card_sdiff_add_card_eq_card (Subset.trans b.tie.sub a.tie.sub)
    omega
  intro z
  exact (a.toCut.append_closed h b.toCut).mp (b.stop (by omega))

theorem closed_test (h : Feasible A w D B I) (x : Tight A w D B I J S) :
    Closed A w D B I J S ↔
    ∀ K T, Tight A w D B I K T → B ∆ J ⊆ B ∆ K → ¬Augment A J S K T := by
  constructor
  · intro q K T t d y
    have := y.2.2
    simp [q K T t y.2.1 d] at this
  · intro q
    refine (closed_iff h x).mpr ((observe_feasible (h.exchange x) _).exhausted_iff.mpr ?_)
    intro K T t
    obtain ⟨k,_,d⟩ := (after_iff h x).mp t
    exact q K T k d

end NR15.Root
