import NR15.Canopy.Select

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}
open NR53.Phys.Reader
open NR53.Phys.Reader.Collect


variable {P : ℕ → Set (Fin n)} {a : ℕ}

theorem Seq.interval (v : Seq L 0 s) (b : k < l) (c : l ≤ t) (d : t < s)
    (p : i ∈ L k) (q : i ∈ L t) : L l ⊆ L t := by
  rcases c.eq_or_lt with rfl|c
  · exact Set.Subset.rfl
  rcases v l t (Nat.zero_le _) c d with e|⟨o,h,r,f,g,x,u,j₀⟩
  · exact e
  rcases v k o (Nat.zero_le _) (b.trans_le h) (r.trans d) with e|⟨z,_,h₀,p₀,_,y,n,y₀⟩
  · exact (Set.disjoint_left.mp g (e p) q).elim
  have m : L z ⊆ L t := v.nested (Nat.zero_le _) (h₀.trans r).le d (p₀ p) q
  exact (j₀ y (m n)).not_ge (y₀ x u).le |>.elim

theorem Seq.by_subsequence (v : Seq L 0 s)
    {f : ℕ → ℕ} (w : ∀ i < b, f i < s)
    (e : ∀ i < b, L (f i) = P i)
    (p : ∀ i j, i < j → j < b → f i < f j)
    (u : ∀ i < b, ∀ o < s, P i ⊆ L o → (P i).Nonempty → ∃ j < b, P j = L o) :
    Seq P 0 b := by
  intro i j _ h₀ r
  have y := h₀.trans r
  have h := p i j h₀ r
  rcases v (f i) (f j) (Nat.zero_le _) h (w _ r) with g|⟨o,a,c,g,m,x,l,k⟩
  · rw [e i y,e j r] at g; exact Or.inl g
  by_cases t : (P i).Nonempty
  · have m₀ := g
    rw [e i y] at m₀
    obtain ⟨z,d,v₀⟩ := u _ y _ (c.trans (w _ r)) m₀ t
    obtain ⟨x₀,hx⟩ := t
    have ht := hx
    rw [← e i y] at ht
    by_cases b₀ : z < i
    · have p₁ : L o ⊆ P i := by
        rw [← v₀,← e _ d,← e _ y]
        exact v.nested (Nat.zero_le _) (p _ _ b₀ y).le (w _ y)
          (by rw [e _ d,v₀];exact m₀ hx) ht
      exact Or.inr ⟨i,le_rfl,h₀,m₀.trans p₁,by rw [← Set.Subset.antisymm p₁ m₀,← e _ r];exact m,
        x,p₁ l,by rw [← e j r];exact k⟩
    by_cases b₁ : (L (f j)).Nonempty
    · have z₀ : z < j := by
          by_contra! q
          have q₀ : f j ≤ f z := q.eq_or_lt.elim (fun e => (congrArg f e).le) (fun g => (p _ _ g d).le)
          have t : L (f j) ⊆ L o := by
            rw [← v₀,← e _ d]
            exact v.interval h q₀ (w _ d) ht (by rw [e _ d,v₀];exact m₀ hx)
          obtain ⟨x₁,hc⟩ := b₁
          exact Set.disjoint_left.mp m (t hc) hc
      exact Or.inr ⟨z,le_of_not_gt b₀,z₀,by rw [v₀];exact m₀,by rw [v₀,← e j r];exact m,
        x,v₀.symm ▸ l,by rw [← e j r];exact k⟩
    have q : P j = ∅ := (e _ r).symm.trans (Set.not_nonempty_iff_eq_empty.mp b₁)
    exact Or.inr ⟨i,le_rfl,h₀,Set.Subset.rfl,by simp [q],x₀,hx,by simp [q]⟩
  exact Or.inl (fun _ f => False.elim (t ⟨_,f⟩))


end NR15.Canopy
