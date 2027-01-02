import NR15.Tier.Board

/-! A pairwise Lipschitz bound gives the interval variation invariant.
Only occupied times are compared, even if an interval has gaps. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream.Board
open NR53 Finset
variable {F : Type} (x : Board F)

def changeSet (i j : ℕ) : Finset (Fin x.n) :=
  univ.filter (fun z => x.label i z.val ≠ x.label j z.val)

theorem changed (i j : ℕ) (r : Fin x.n) :
    r ∈ x.changeSet i j ↔ x.label i r.val ≠ x.label j r.val := by simp [changeSet]

def Lipschitz : Prop :=
  ∀ i j, x.Asks i → x.Asks j → i ≤ j → (x.changeSet i j).card ≤ 2*(j-i)

variable {x} {l k i : ℕ}

theorem Active.asks (h : x.Active l k i) (e : l+k ≤ x.t) : x.Asks i :=
  ⟨lt_of_lt_of_le h.2.1 e,h.2.2⟩

theorem Active.extend (h : x.Active l k i) : x.Active l (k+1) i :=
  ⟨h.1,by have := h.2.1; omega,h.2.2⟩

theorem Active.prev (h : x.Active l (k+1) i) (e : i ≠ l+k) : x.Active l k i :=
  ⟨h.1,by have := h.2.1; omega,h.2.2⟩

theorem mixed_add (h : x.Active l k i) :
    x.mixed l (k+1) ⊆ x.mixed l k ∪ x.changeSet i (l+k) := by
  intro r hr
  obtain ⟨u,v,hu,hv,e⟩ := (x.mixed_iff _ _ _).mp hr
  rw [mem_union,x.changed,x.mixed_iff]
  by_contra! n
  have same (w : ℕ) (p : x.Active l (k+1) w) : x.label w r.val = x.label i r.val := by
    by_cases g : w = l+k
    · rw [g,n.2]
    exact n.1 w i (p.prev g) h
  exact e ((same _ hu).trans (same _ hv).symm)

theorem mixed_zero (h : ∀ i, ¬ x.Active l k i) : x.mixed l (k+1) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro r hr
  obtain ⟨u,v,hu,hv,e⟩ := (x.mixed_iff _ _ _).mp hr
  have a : u = l+k := by by_contra g; exact h _ (hu.prev g)
  have b : v = l+k := by by_contra g; exact h _ (hv.prev g)
  exact e (by rw [a,b])

theorem Lipschitz.bound (h : x.Lipschitz) (e : l+k ≤ x.t) :
    (∀ i, ¬ x.Active l k i) ∨
      ∃ i, x.Active l k i ∧ (x.mixed l k).card ≤ 2*(i-l) := by
  induction k with
  | zero =>
    left
    intro i hi
    have := hi.1
    have := hi.2.1
    omega
  | succ k ih =>
    have d : l+k ≤ x.t := by omega
    by_cases z : x.used (l+k) = true
    · have a : x.Active l (k+1) (l+k) := ⟨by omega,by omega,z⟩
      refine Or.inr ⟨_,a,?_⟩
      rcases ih d with q | ⟨i,hi,p⟩
      · rw [mixed_zero q,card_empty]
        exact Nat.zero_le _
      · have m := (card_le_card (mixed_add hi)).trans (card_union_le _ _)
        have u := hi.2.1
        have := hi.1
        have := h i _ (hi.asks d) (a.asks e) u.le
        omega
    have eq (i) : x.Active l (k+1) i ↔ x.Active l k i :=
      ⟨fun g => g.prev (fun c => z (c ▸ g.2.2)),Active.extend⟩
    have w : x.mixed l (k+1) = x.mixed l k := by ext; simp [mixed_iff,eq]
    simp only [eq,w]
    exact ih d

theorem Lipschitz.variation (h : x.Lipschitz) (e : l+k ≤ x.t) :
    (x.mixed l k).card ≤ 2*k := by
  rcases h.bound e with q | ⟨i,hi,p⟩
  · have z : x.mixed l k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨u,_,hu,_⟩ := (x.mixed_iff _ _ _).mp hr
      exact q _ hu
    simp [z]
  · have := hi.2.1
    omega

end NR15.Tier.Stream.Board
